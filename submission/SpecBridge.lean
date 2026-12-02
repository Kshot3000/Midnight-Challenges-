import Solution.MidnightSHA256Pareto.Synth
import Midnight.SHA256.Spec

/-!
# Bridge between the round-by-round SHA-256 description and the reference specification

Encoding of the round trace. The circuit reasons about `A t`, `E t` for `t ≤ 64` together with
the "history" `A (-1), A (-2), A (-3)` (= IV words `b, c, d`) and `E (-1), E (-2), E (-3)`
(= IV words `f, g, h`). To keep every statement free of integer or truncated-subtraction
indices, `A E : ℕ → ℕ` are indexed with a SHIFT BY 3:

* `A (t + 3)` is the circuit's `A t` (so `A 3 = H0[0]`, `A 4` is the circuit's `A 1`, and
  `A 67` is the circuit's `A 64`);
* `A 2, A 1, A 0` are the circuit's `A (-1), A (-2), A (-3)`, i.e. `H0[1], H0[2], H0[3]`;
* likewise `E (t + 3)` is the circuit's `E t`, and `E 2, E 1, E 0 = H0[5], H0[6], H0[7]`.

With this encoding the round recurrence for `t < 64` reads
`A (t + 4) = (T1 + T2) % 2^32`, `E (t + 4) = (A t + T1) % 2^32` with
`T1 = E t + Σ1 (E (t+3)) + Ch (E (t+3)) (E (t+2)) (E (t+1)) + K t + W t` and
`T2 = Σ0 (A (t+3)) + Maj (A (t+3)) (A (t+2)) (A (t+1))`; round `t` only mentions indices
`≤ t + 4`, so a trace can be established one round at a time (`IsTraceUpTo W A E n`
is extended by `IsTraceUpTo.succ`). The message schedule `W : ℕ → ℕ` is unshifted.
-/

open Specs.SHA256
namespace II2.Spec

theorem fin_foldl_eq_range {α : Type} (n : ℕ) (f : α → Fin n → α) (g : α → ℕ → α)
    (hfg : ∀ x (i : Fin n), f x i = g x i.val) (x : α) :
    Fin.foldl n f x = (List.range n).foldl g x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, ih (fun x i => f x i.castSucc) (fun x i => hfg x i.castSucc) x,
      hfg, List.range_succ, List.foldl_append]
    rfl

def stateAt (W : ℕ → ℕ) : ℕ → Vector ℕ 8
  | 0 => H0
  | t + 1 => sha256Round (stateAt W t) (II2.kc t) (W t)

theorem kc_eq (t : ℕ) (h : t < 64) : II2.kc t = (K[t]'h).toNat := by
  revert t; decide +kernel

theorem sha256Compress_eq (w : Vector ℕ 64) :
    sha256Compress H0 w = stateAt (fun t => w.toArray.getD t 0) 64 := by
  unfold sha256Compress
  rw [fin_foldl_eq_range 64 _ (fun s t => sha256Round s (II2.kc t) (w.toArray.getD t 0))]
  · have : ∀ n, (List.range n).foldl (fun s t => sha256Round s (II2.kc t) (w.toArray.getD t 0)) H0
        = stateAt (fun t => w.toArray.getD t 0) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl
    exact this 64
  · intro s i
    obtain ⟨i, hi⟩ := i
    simp [kc_eq i hi, hi]

theorem iv_eq (i : ℕ) (h : i < 8) : II2.iv i = H0[i]'h := by
  revert i; decide +kernel

def T1 (W E : ℕ → ℕ) (t : ℕ) : ℕ :=
  E t + upperSigma1 (E (t + 3)) + Ch (E (t + 3)) (E (t + 2)) (E (t + 1)) + II2.kc t + W t

def T2 (A : ℕ → ℕ) (t : ℕ) : ℕ :=
  upperSigma0 (A (t + 3)) + Maj (A (t + 3)) (A (t + 2)) (A (t + 1))

def RoundStep (W A E : ℕ → ℕ) (t : ℕ) : Prop :=
  A (t + 4) = (T1 W E t + T2 A t) % 2 ^ 32 ∧ E (t + 4) = (A t + T1 W E t) % 2 ^ 32

def InitState (A E : ℕ → ℕ) : Prop :=
  A 3 = II2.iv 0 ∧ A 2 = II2.iv 1 ∧ A 1 = II2.iv 2 ∧ A 0 = II2.iv 3 ∧
  E 3 = II2.iv 4 ∧ E 2 = II2.iv 5 ∧ E 1 = II2.iv 6 ∧ E 0 = II2.iv 7

def IsTraceUpTo (W A E : ℕ → ℕ) (n : ℕ) : Prop :=
  InitState A E ∧ ∀ t, t < n → RoundStep W A E t

theorem IsTraceUpTo.zero {W A E : ℕ → ℕ} (h : InitState A E) : IsTraceUpTo W A E 0 :=
  ⟨h, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩

/-- Extend a trace by one round. -/
theorem IsTraceUpTo.succ {W A E : ℕ → ℕ} {n : ℕ} (h : IsTraceUpTo W A E n)
    (r : RoundStep W A E n) : IsTraceUpTo W A E (n + 1) :=
  ⟨h.1, fun t ht => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | rfl
    · exact h.2 t h'
    · exact r⟩

/-- The trace seen as a state vector `(a, b, c, d, e, f, g, h)` after `t` rounds. -/
def stateOf (A E : ℕ → ℕ) (t : ℕ) : Vector ℕ 8 :=
  #v[A (t + 3), A (t + 2), A (t + 1), A t, E (t + 3), E (t + 2), E (t + 1), E t]

theorem H0_eq :
    H0 = #v[II2.iv 0, II2.iv 1, II2.iv 2, II2.iv 3, II2.iv 4, II2.iv 5, II2.iv 6, II2.iv 7] := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> simp [iv_eq]

theorem sha256Round_mk (a b c d e f g h k w : ℕ) :
    sha256Round #v[a, b, c, d, e, f, g, h] k w =
      #v[add32 (add32 (add32 (add32 (add32 h (upperSigma1 e)) (Ch e f g)) k) w)
            (add32 (upperSigma0 a) (Maj a b c)), a, b, c,
         add32 d (add32 (add32 (add32 (add32 h (upperSigma1 e)) (Ch e f g)) k) w), e, f, g] := rfl

/-- One spec round applied to a state read off a trace, in closed form. -/
theorem round_stateOf (W A E : ℕ → ℕ) (t : ℕ) :
    sha256Round (stateOf A E t) (II2.kc t) (W t) =
      #v[(T1 W E t + T2 A t) % 2 ^ 32, A (t + 3), A (t + 2), A (t + 1),
         (A t + T1 W E t) % 2 ^ 32, E (t + 3), E (t + 2), E (t + 1)] := by
  rw [stateOf, sha256Round_mk]
  have e1 : add32 (add32 (add32 (add32 (add32 (E t) (upperSigma1 (E (t + 3))))
      (Ch (E (t + 3)) (E (t + 2)) (E (t + 1)))) (II2.kc t)) (W t))
      (add32 (upperSigma0 (A (t + 3))) (Maj (A (t + 3)) (A (t + 2)) (A (t + 1)))) =
      (T1 W E t + T2 A t) % 2 ^ 32 := by
    simp only [T1, T2, add32]; omega
  have e2 : add32 (A t) (add32 (add32 (add32 (add32 (E t) (upperSigma1 (E (t + 3))))
      (Ch (E (t + 3)) (E (t + 2)) (E (t + 1)))) (II2.kc t)) (W t)) =
      (A t + T1 W E t) % 2 ^ 32 := by
    simp only [T1, add32]; omega
  rw [e1, e2]

theorem stateAt_zero (W A E : ℕ → ℕ) (h : InitState A E) : stateAt W 0 = stateOf A E 0 := by
  obtain ⟨a3, a2, a1, a0, e3, e2, e1, e0⟩ := h
  simp only [stateAt, stateOf, a3, a2, a1, a0, e3, e2, e1, e0, Nat.zero_add]
  exact H0_eq

theorem stateAt_succ (W A E : ℕ → ℕ) (t : ℕ) (ih : stateAt W t = stateOf A E t)
    (r : RoundStep W A E t) : stateAt W (t + 1) = stateOf A E (t + 1) := by
  obtain ⟨r1, r2⟩ := r
  rw [stateAt, ih, round_stateOf, ← r1, ← r2]
  rfl

theorem stateAt_eq_stateOf (W A E : ℕ → ℕ) (n : ℕ) (h : IsTraceUpTo W A E n) :
    ∀ t, t ≤ n → stateAt W t = stateOf A E t := by
  intro t
  induction t with
  | zero => intro _; exact stateAt_zero W A E h.1
  | succ t ih => intro ht; exact stateAt_succ W A E t (ih (by omega)) (h.2 t (by omega))

def schedFn (b : ℕ → ℕ) (t : ℕ) : ℕ :=
  if h : t < 16 then b t else
    (lowerSigma1 (schedFn b (t - 2)) + schedFn b (t - 7) + lowerSigma0 (schedFn b (t - 15)) +
      schedFn b (t - 16)) % 2 ^ 32
termination_by t
decreasing_by all_goals omega

theorem schedFn_lt (b : ℕ → ℕ) (t : ℕ) (h : 16 ≤ t) :
    schedFn b t = (lowerSigma1 (schedFn b (t - 2)) + schedFn b (t - 7) +
      lowerSigma0 (schedFn b (t - 15)) + schedFn b (t - 16)) % 2 ^ 32 := by
  rw [schedFn]; simp [show ¬ t < 16 by omega]

theorem schedFn_init (b : ℕ → ℕ) (t : ℕ) (h : t < 16) : schedFn b t = b t := by
  rw [schedFn]; simp [h]

def msgStep (w : Vector ℕ 64) (i : ℕ) : Vector ℕ 64 :=
  if h : i + 16 < 64 then
    w.set (i + 16) (add32 (add32 (lowerSigma1 w[i + 16 - 2]!) w[i + 16 - 7]!)
                    (add32 (lowerSigma0 w[i + 16 - 15]!) w[i + 16 - 16]!)) h
  else w

def msgInit (b : Vector ℕ 16) : Vector ℕ 64 :=
  Vector.mapFinRange 64 fun i => if h : i.val < 16 then b.get ⟨i.val, h⟩ else 0

theorem messageSchedule_eq (b : Vector ℕ 16) :
    messageSchedule b = (List.range 48).foldl msgStep (msgInit b) := by
  unfold messageSchedule
  rw [fin_foldl_eq_range 48 _ msgStep]
  · rfl
  · intro w i
    obtain ⟨i, hi⟩ := i
    have h1 : w[i + 14]! = w[i + 14] := by simp [show i + 14 < 64 by omega]
    have h2 : w[i + 9]! = w[i + 9] := by simp [show i + 9 < 64 by omega]
    have h3 : w[i + 1]! = w[i + 1] := by simp [show i + 1 < 64 by omega]
    have h4 : w[i]! = w[i] := by simp [show i < 64 by omega]
    simp [msgStep, show i + 16 < 64 by omega, h1, h2, h3, h4]

def blockFn (b : Vector ℕ 16) (i : ℕ) : ℕ := b.toArray.getD i 0

theorem msgSteps_getElem (b : Vector ℕ 16) :
    ∀ n, n ≤ 48 → ∀ k (hk : k < 64),
      ((List.range n).foldl msgStep (msgInit b))[k] =
        if k < 16 + n then schedFn (blockFn b) k else 0 := by
  intro n
  induction n with
  | zero =>
    intro _ k hk
    simp only [List.range_zero, List.foldl_nil, msgInit, Vector.getElem_mapFinRange]
    by_cases h : k < 16
    · simp [h, schedFn_init _ _ h, blockFn]
      rfl
    · simp [h]
  | succ n ih =>
    intro hn k hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set w := (List.range n).foldl msgStep (msgInit b) with hw
    have g : ∀ j (hj : j < 64), w[j]! = w[j] := fun j hj => by simp [hj]
    have i1 := ih (by omega) (n + 14) (by omega)
    have i2 := ih (by omega) (n + 9) (by omega)
    have i3 := ih (by omega) (n + 1) (by omega)
    have i4 := ih (by omega) n (by omega)
    simp only [msgStep, show n + 16 < 64 by omega, dite_true, Vector.getElem_set]
    have e1 : n + 16 - 2 = n + 14 := by omega
    have e2 : n + 16 - 7 = n + 9 := by omega
    have e3 : n + 16 - 15 = n + 1 := by omega
    have e4 : n + 16 - 16 = n := by omega
    simp only [e1, e2, e3, e4]
    rw [g (n + 14) (by omega), g (n + 9) (by omega), g (n + 1) (by omega),
      g n (by omega), i1, i2, i3, i4]
    simp only [show n + 14 < 16 + n from by omega, show n + 9 < 16 + n from by omega,
      show n + 1 < 16 + n from by omega, show n < 16 + n from by omega, ite_true]
    by_cases hkk : n + 16 = k
    · simp only [hkk, ite_true, show k < 16 + (n + 1) by omega]
      rw [← hkk, schedFn_lt (blockFn b) (n + 16) (by omega)]
      simp only [e1, e2, e3, e4, add32]
      omega
    · simp only [hkk, ite_false]
      rw [ih (by omega) k hk]
      have : (k < 16 + n) ↔ (k < 16 + (n + 1)) := by omega
      simp only [this]

theorem messageSchedule_getD (b : Vector ℕ 16) (t : ℕ) (ht : t < 64) :
    (messageSchedule b).toArray.getD t 0 = schedFn (blockFn b) t := by
  rw [messageSchedule_eq]
  have := msgSteps_getElem b 48 le_rfl t ht
  simp only [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray] at *
  simp [ht, this]

open Midnight.SHA256 in
def byteOf (message : Spec.Message) (i : ℕ) : ℕ := message.toList.getD i 0

open Midnight.SHA256 in
def msgWord (message : Spec.Message) (t : ℕ) : ℕ :=
  bytesToWord32BE (byteOf message (4 * t)) (byteOf message (4 * t + 1))
    (byteOf message (4 * t + 2)) (byteOf message (4 * t + 3))

open Midnight.SHA256 in
def wInit (message : Spec.Message) (t : ℕ) : ℕ :=
  if t < 6 then msgWord message t else II2.wConst t

def padTail : List ℕ := [128] ++ List.replicate 31 0 ++ [0, 0, 0, 0, 0, 0, 0, 192]

open Midnight.SHA256 in
theorem paddedBytes_eq (message : Spec.Message) :
    Spec.paddedBytes message = message.toList ++ padTail := by
  simp [Spec.paddedBytes, padTail, List.append_assoc]

theorem padTail_words : ∀ i, 6 ≤ i → i < 16 →
    bytesToWord32BE (padTail.getD (4 * i - 24) 0) (padTail.getD (4 * i + 1 - 24) 0)
      (padTail.getD (4 * i + 2 - 24) 0) (padTail.getD (4 * i + 3 - 24) 0) = II2.wConst i := by
  decide +kernel

open Midnight.SHA256 in
theorem block_getElem (message : Spec.Message) (i : ℕ) (hi : i < 16) :
    (Spec.block message)[i] = wInit message i := by
  have key : ∀ j, j < 64 → (Spec.paddedBytes message).getD j 0 =
      if j < 24 then byteOf message j else padTail.getD (j - 24) 0 := by
    intro j hj
    rw [paddedBytes_eq]
    have hl : message.toList.length = 24 := by simp
    by_cases h : j < 24
    · rw [List.getD_append _ _ _ _ (by omega)]; simp [h, byteOf]
    · rw [List.getD_append_right _ _ _ _ (by omega)]; simp [h, hl]
  simp only [Spec.block, Specs.SHA256.bytesToBlock, Vector.getElem_mapFinRange,
    Spec.paddedBlockBytes]
  rw [key _ (by omega), key _ (by omega), key _ (by omega), key _ (by omega)]
  unfold wInit
  by_cases h6 : i < 6
  · simp only [h6, ite_true, show 4 * i < 24 by omega, show 4 * i + 1 < 24 by omega,
      show 4 * i + 2 < 24 by omega, show 4 * i + 3 < 24 by omega, msgWord]
  · simp only [h6, ite_false, show ¬ 4 * i < 24 by omega, show ¬ 4 * i + 1 < 24 by omega,
      show ¬ 4 * i + 2 < 24 by omega, show ¬ 4 * i + 3 < 24 by omega]
    exact padTail_words i (by omega) hi

/-! ## Schedule predicates -/

open Midnight.SHA256 in
/-- The 16 initial schedule words: big-endian message words, then the padding constants. -/
def SchedInit (message : Spec.Message) (W : ℕ → ℕ) : Prop :=
  (∀ t, t < 6 → W t = msgWord message t) ∧ W 6 = 0x80000000 ∧
    (∀ t, 7 ≤ t → t ≤ 14 → W t = 0) ∧ W 15 = 192

/-- The schedule recurrence at index `t`. -/
def SchedStep (W : ℕ → ℕ) (t : ℕ) : Prop :=
  W t = (lowerSigma1 (W (t - 2)) + W (t - 7) + lowerSigma0 (W (t - 15)) + W (t - 16)) % 2 ^ 32

open Midnight.SHA256 in
def IsScheduleUpTo (message : Spec.Message) (W : ℕ → ℕ) (n : ℕ) : Prop :=
  SchedInit message W ∧ ∀ t, 16 ≤ t → t < n → SchedStep W t

open Midnight.SHA256 in
abbrev IsSchedule (message : Spec.Message) (W : ℕ → ℕ) : Prop := IsScheduleUpTo message W 64

open Midnight.SHA256 in
theorem IsScheduleUpTo.succ {message : Spec.Message} {W : ℕ → ℕ} {n : ℕ}
    (h : IsScheduleUpTo message W n) (hn : 16 ≤ n) (r : SchedStep W n) :
    IsScheduleUpTo message W (n + 1) :=
  ⟨h.1, fun t h16 ht => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | rfl
    · exact h.2 t h16 h'
    · exact r⟩

open Midnight.SHA256 in
/-- The schedule computed from the spec's own block. -/
def Wfn (message : Spec.Message) : ℕ → ℕ := schedFn (blockFn (Spec.block message))

open Midnight.SHA256 in
theorem blockFn_eq (message : Spec.Message) (i : ℕ) (hi : i < 16) :
    blockFn (Spec.block message) i = wInit message i := by
  rw [← block_getElem message i hi, blockFn]
  simp [hi]

open Midnight.SHA256 in
theorem schedInit_iff (message : Spec.Message) (W : ℕ → ℕ) :
    SchedInit message W ↔ ∀ t, t < 16 → W t = wInit message t := by
  constructor
  · rintro ⟨h0, h6, h7, h15⟩ t ht
    unfold wInit
    by_cases h : t < 6
    · simp [h, h0 t h]
    · simp only [h, ite_false]
      by_cases e6 : t = 6
      · subst e6; simpa [II2.wConst] using h6
      · by_cases e15 : t = 15
        · subst e15; simpa [II2.wConst] using h15
        · simp [II2.wConst, e6, e15, h7 t (by omega) (by omega)]
  · intro h
    refine ⟨fun t ht => ?_, ?_, fun t h1 h2 => ?_, ?_⟩
    · rw [h t (by omega)]; simp [wInit, ht]
    · rw [h 6 (by omega)]; simp [wInit, II2.wConst]
    · rw [h t (by omega)]; simp [wInit, II2.wConst, show ¬ t < 6 by omega, show t ≠ 6 by omega,
        show t ≠ 15 by omega]
    · rw [h 15 (by omega)]; simp [wInit, II2.wConst]

open Midnight.SHA256 in
theorem Wfn_isSchedule (message : Spec.Message) : IsSchedule message (Wfn message) := by
  refine ⟨(schedInit_iff _ _).2 fun t ht => ?_, fun t h1 _ => ?_⟩
  · rw [Wfn, schedFn_init _ _ ht, blockFn_eq _ _ ht]
  · exact schedFn_lt _ _ h1

open Midnight.SHA256 in
/-- The recurrences determine the schedule. -/
theorem schedule_unique (message : Spec.Message) (W : ℕ → ℕ) (h : IsSchedule message W) :
    ∀ t, t < 64 → W t = Wfn message t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases h16 : t < 16
    · rw [(schedInit_iff _ _).1 h.1 t h16, Wfn, schedFn_init _ _ h16, blockFn_eq _ _ h16]
    · have hs := h.2 t (by omega) ht
      rw [SchedStep] at hs
      rw [hs, Wfn, schedFn_lt _ _ (by omega), ih (t - 2) (by omega) (by omega),
        ih (t - 7) (by omega) (by omega), ih (t - 15) (by omega) (by omega),
        ih (t - 16) (by omega) (by omega)]
      rfl

open Midnight.SHA256 in
theorem messageSchedule_block_getD (message : Spec.Message) (t : ℕ) (ht : t < 64) :
    (messageSchedule (Spec.block message)).toArray.getD t 0 = Wfn message t :=
  messageSchedule_getD _ t ht

theorem stateAt_congr (W W' : ℕ → ℕ) (n : ℕ) (h : ∀ t, t < n → W t = W' t) :
    stateAt W n = stateAt W' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt, stateAt, ih (fun t ht => h t (by omega)), h n (by omega)]

/-- The final working variables `S` (shifted indices: circuit `A 64, A 63, A 62, A 61` is
`A 67, A 66, A 65, A 64` here). -/
def finalWord (A E : ℕ → ℕ) (k : ℕ) : ℕ := if k < 4 then A (67 - k) else E (71 - k)

/-- Digest word `k`: `(H0[k] + S k) % 2^32`. -/
def outWord (A E : ℕ → ℕ) (k : ℕ) : ℕ := (II2.iv k + finalWord A E k) % 2 ^ 32

open Midnight.SHA256 in
theorem hashWords_eq (message : Spec.Message) (W A E : ℕ → ℕ)
    (hW : IsSchedule message W) (hT : IsTraceUpTo W A E 64) :
    Spec.hashWords message = Vector.ofFn (fun k : Fin 8 => outWord A E k) := by
  rw [Spec.hashWords_eq_compressBlock, compressBlock, sha256Compress_eq,
    stateAt_congr _ (Wfn message) 64 (fun t ht => by
      rw [messageSchedule_block_getD message t ht]),
    ← stateAt_congr W (Wfn message) 64 (fun t ht => schedule_unique message W hW t ht),
    stateAt_eq_stateOf W A E 64 hT 64 le_rfl]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_mapFinRange, Vector.getElem_ofFn, outWord, finalWord, add32,
    stateOf]
  rw [iv_eq i hi]
  interval_cases i <;> simp

open Midnight.SHA256 in
theorem hashWords_getElem (message : Spec.Message) (W A E : ℕ → ℕ)
    (hW : IsSchedule message W) (hT : IsTraceUpTo W A E 64) (k : ℕ) (hk : k < 8) :
    (Spec.hashWords message)[k] = (II2.iv k + finalWord A E k) % 2 ^ 32 := by
  rw [hashWords_eq message W A E hW hT]
  simp [outWord]

open Midnight.SHA256 in
theorem digest_getElem (message : Spec.Message) (W A E : ℕ → ℕ)
    (hW : IsSchedule message W) (hT : IsTraceUpTo W A E 64) (j : ℕ) (hj : j < 32) :
    (Spec.digest message)[j] =
      Spec.wordByte ((II2.iv (j / 4) + finalWord A E (j / 4)) % 2 ^ 32) ⟨j % 4, by omega⟩ := by
  rw [Spec.digest, Spec.encodeDigest, Vector.getElem_mapFinRange, hashWords_eq message W A E hW hT]
  simp [outWord]

open Midnight.SHA256 in
/-- Full digest vector expressed directly from any valid schedule and 64-round trace. -/
theorem digest_of_trace (message : Spec.Message) (W A E : ℕ → ℕ)
    (hW : IsSchedule message W) (hT : IsTraceUpTo W A E 64) :
    Spec.digest message =
      Vector.ofFn (fun j : Fin 32 => Spec.wordByte (outWord A E (j.val / 4)) ⟨j.val % 4, by omega⟩) := by
  apply Vector.ext
  intro j hj
  rw [digest_getElem message W A E hW hT j hj, Vector.getElem_ofFn]
  rfl

/-! ## Honest functions -/

/-- `A` in shifted indexing: `Afn s` is the circuit's `A (s - 3)`. -/
def Afn (message : Midnight.SHA256.Spec.Message) (s : ℕ) : ℕ :=
  if s < 3 then II2.iv (3 - s) else (stateAt (Wfn message) (s - 3))[0]!

def Efn (message : Midnight.SHA256.Spec.Message) (s : ℕ) : ℕ :=
  if s < 3 then II2.iv (7 - s) else (stateAt (Wfn message) (s - 3))[4]!

theorem Afn_succ (message : Midnight.SHA256.Spec.Message) (t : ℕ) :
    Afn message (t + 3) = (stateAt (Wfn message) t)[0]! := by simp [Afn]

theorem Efn_succ (message : Midnight.SHA256.Spec.Message) (t : ℕ) :
    Efn message (t + 3) = (stateAt (Wfn message) t)[4]! := by simp [Efn]

theorem honest_init (message : Midnight.SHA256.Spec.Message) :
    InitState (Afn message) (Efn message) := by
  have a3 : Afn message 3 = II2.iv 0 := by
    have := Afn_succ message 0
    rw [stateAt, H0_eq] at this
    exact this
  have e3 : Efn message 3 = II2.iv 4 := by
    have := Efn_succ message 0
    rw [stateAt, H0_eq] at this
    exact this
  refine ⟨a3, ?_, ?_, ?_, e3, ?_, ?_, ?_⟩ <;> simp only [Afn, Efn] <;> rfl

theorem honest_key (message : Midnight.SHA256.Spec.Message) (t : ℕ)
    (ih : stateOf (Afn message) (Efn message) t = stateAt (Wfn message) t) :
    stateAt (Wfn message) (t + 1) =
        #v[(T1 (Wfn message) (Efn message) t + T2 (Afn message) t) % 2 ^ 32,
          Afn message (t + 3), Afn message (t + 2), Afn message (t + 1),
          (Afn message t + T1 (Wfn message) (Efn message) t) % 2 ^ 32,
          Efn message (t + 3), Efn message (t + 2), Efn message (t + 1)] := by
  rw [stateAt, ← ih, round_stateOf]

theorem vec8_get0 (a b c d e f g h : ℕ) :
    (#v[a, b, c, d, e, f, g, h] : Vector ℕ 8)[0]! = a := by simp

theorem vec8_get4 (a b c d e f g h : ℕ) :
    (#v[a, b, c, d, e, f, g, h] : Vector ℕ 8)[4]! = e := by simp

theorem honest_round (message : Midnight.SHA256.Spec.Message) (t : ℕ)
    (ih : stateOf (Afn message) (Efn message) t = stateAt (Wfn message) t) :
    RoundStep (Wfn message) (Afn message) (Efn message) t := by
  have key := honest_key message t ih
  have hA : Afn message (t + 4) = (stateAt (Wfn message) (t + 1))[0]! := Afn_succ message (t + 1)
  have hE : Efn message (t + 4) = (stateAt (Wfn message) (t + 1))[4]! := Efn_succ message (t + 1)
  rw [key, vec8_get0] at hA
  rw [key, vec8_get4] at hE
  exact ⟨hA, hE⟩

theorem stateOf_honest (message : Midnight.SHA256.Spec.Message) :
    ∀ t, stateOf (Afn message) (Efn message) t = stateAt (Wfn message) t := by
  intro t
  induction t with
  | zero => exact (stateAt_zero _ _ _ (honest_init message)).symm
  | succ t ih =>
    exact (stateAt_succ _ _ _ t ih.symm (honest_round message t ih)).symm

theorem honest_isTrace (message : Midnight.SHA256.Spec.Message) (n : ℕ) :
    IsTraceUpTo (Wfn message) (Afn message) (Efn message) n :=
  ⟨honest_init message, fun t _ => honest_round message t (stateOf_honest message t)⟩

/-- The recurrences determine `A` and `E` (given a schedule). Shifted indices: `A s` is the
circuit's `A (s - 3)`; `s ≤ 67` covers circuit rounds `-3 .. 64`. -/
theorem trace_unique (message : Midnight.SHA256.Spec.Message) (W A E : ℕ → ℕ)
    (hW : IsSchedule message W) (hT : IsTraceUpTo W A E 64) :
    ∀ s, s ≤ 67 → A s = Afn message s ∧ E s = Efn message s := by
  intro s hs
  by_cases h3 : s < 3
  · obtain ⟨a3, a2, a1, a0, e3, e2, e1, e0⟩ := hT.1
    obtain ⟨b3, b2, b1, b0, f3, f2, f1, f0⟩ := honest_init message
    interval_cases s
    · exact ⟨a0.trans b0.symm, e0.trans f0.symm⟩
    · exact ⟨a1.trans b1.symm, e1.trans f1.symm⟩
    · exact ⟨a2.trans b2.symm, e2.trans f2.symm⟩
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
    have h1 := stateAt_eq_stateOf W A E 64 hT t (by omega)
    have h2 := stateOf_honest message t
    have h3 : stateAt W t = stateAt (Wfn message) t :=
      stateAt_congr W (Wfn message) t (fun u hu => schedule_unique message W hW u (by omega))
    have h4 : stateOf A E t = stateOf (Afn message) (Efn message) t := by
      rw [← h1, h3, h2]
    constructor
    · have := congrArg (fun v => v[0]!) h4
      simpa [stateOf] using this
    · have := congrArg (fun v => v[4]!) h4
      simpa [stateOf] using this

/-! ## Constants and folded schedules/rounds -/

theorem kc_lt : ∀ t, t < 64 → II2.kc t < 2 ^ 32 := by decide +kernel
theorem iv_lt : ∀ i, i < 8 → II2.iv i < 2 ^ 32 := by decide +kernel
theorem wConst_lt : ∀ t, t < 16 → II2.wConst t < 2 ^ 32 := by decide +kernel
theorem schedConst_lt : ∀ t, t < 64 → II2.schedConst t < 4 * 2 ^ 32 := by decide +kernel
theorem schedConst_62 : II2.schedConst 62 = 0 := by decide
theorem schedConst_63 : II2.schedConst 63 = 0 := by decide

/-- Round 0 with the IV-only parts folded into constants. Indices are shifted by 3: `E 4`
is the circuit's `E 1` and `A 4` is `A 1`. -/
theorem round0_folded (W A E : ℕ → ℕ) (h : IsTraceUpTo W A E 1) :
    E 4 = (II2.m32 (II2.iv 3 + II2.t1Const) + W 0) % 2 ^ 32 ∧
    A 4 = (II2.m32 (II2.t1Const + II2.t2Const) + W 0) % 2 ^ 32 := by
  obtain ⟨⟨a3, a2, a1, a0, e3, e2, e1, e0⟩, hr⟩ := h
  obtain ⟨r1, r2⟩ := hr 0 (by omega)
  simp only [T1, T2, Nat.zero_add, a3, a2, a1, a0, e3, e2, e1, e0] at r1 r2
  simp only [II2.t1Const, II2.t2Const, II2.m32]
  constructor <;> omega

/-- Converse of `round0_folded`: folded equations for `E 4` and `A 4` establish `RoundStep W A E 0`. -/
theorem roundStep0_of_folded {W A E : ℕ → ℕ} (hi : InitState A E)
    (hE : E 4 = (II2.m32 (II2.iv 3 + II2.t1Const) + W 0) % 2 ^ 32)
    (hA : A 4 = (II2.m32 (II2.t1Const + II2.t2Const) + W 0) % 2 ^ 32) :
    RoundStep W A E 0 := by
  obtain ⟨a3, a2, a1, a0, e3, e2, e1, e0⟩ := hi
  simp only [RoundStep, T1, T2, Nat.zero_add, a3, a2, a1, a0, e3, e2, e1, e0]
  simp only [II2.t1Const, II2.t2Const, II2.m32] at hE hA
  constructor <;> omega

/-! ## The message block and constant-folded schedule terms -/

open Midnight.SHA256 in
theorem byteOf_eq (message : Spec.Message) (j : ℕ) (hj : j < 24) :
    byteOf message j = message[j] := by
  simp [byteOf, hj]

open Midnight.SHA256 in
/-- Words `0..5` of the block are the big-endian words of the message bytes. -/
theorem block_getElem_message (message : Spec.Message) (i : ℕ) (hi : i < 6) :
    (Spec.block message)[i]'(by omega) =
      message[4 * i]'(by omega) * 2 ^ 24 + message[4 * i + 1]'(by omega) * 2 ^ 16 +
        message[4 * i + 2]'(by omega) * 2 ^ 8 + message[4 * i + 3]'(by omega) := by
  rw [block_getElem message i (by omega)]
  simp only [wInit, hi, ite_true, msgWord, bytesToWord32BE]
  rw [byteOf_eq _ _ (by omega), byteOf_eq _ _ (by omega), byteOf_eq _ _ (by omega),
    byteOf_eq _ _ (by omega)]

open Midnight.SHA256 in
theorem block_getElem_six (message : Spec.Message) :
    (Spec.block message)[6] = 0x80000000 := by
  rw [block_getElem message 6 (by omega)]; simp [wInit, II2.wConst]

open Midnight.SHA256 in
theorem block_getElem_zero (message : Spec.Message) (i : ℕ) (h1 : 7 ≤ i) (h2 : i ≤ 14) :
    (Spec.block message)[i]'(by omega) = 0 := by
  rw [block_getElem message i (by omega)]
  simp [wInit, II2.wConst, show ¬ i < 6 by omega, show i ≠ 6 by omega, show i ≠ 15 by omega]

open Midnight.SHA256 in
theorem block_getElem_len (message : Spec.Message) : (Spec.block message)[15] = 192 := by
  rw [block_getElem message 15 (by omega)]; simp [wInit, II2.wConst]

open Midnight.SHA256 in
/-- Any schedule of `message` has the block as its first 16 words. -/
theorem block_eq_W (message : Spec.Message) (W : ℕ → ℕ) (h : IsSchedule message W)
    (i : ℕ) (hi : i < 16) : (Spec.block message)[i] = W i := by
  rw [block_getElem message i hi, ← (schedInit_iff message W).1 h.1 i hi]

open Midnight.SHA256 in
/-- The circuit's padding constants are the schedule words `6 .. 15`. -/
theorem wConst_eq_W (message : Spec.Message) (W : ℕ → ℕ) (h : IsSchedule message W)
    (t : ℕ) (h1 : 6 ≤ t) (h2 : t ≤ 15) : II2.wConst t = W t := by
  rw [(schedInit_iff message W).1 h.1 t (by omega)]
  simp [wInit, show ¬ t < 6 by omega]

open Midnight.SHA256 in
/-- Same as `wConst_eq_W` assuming only `SchedInit`. -/
theorem wConst_eq_W_of_init (message : Spec.Message) (W : ℕ → ℕ) (h : SchedInit message W)
    (t : ℕ) (h1 : 6 ≤ t) (h2 : t ≤ 15) : II2.wConst t = W t := by
  rw [(schedInit_iff message W).1 h t (by omega)]
  simp [wInit, show ¬ t < 6 by omega]

open Midnight.SHA256 in
/-- Constant-folding identity for `II2.schedConst`: replacing the constant-window terms
(`s1Const`, `s0Const`, `constW`) by `0` and adding `II2.schedConst t` recovers the full
message-schedule sum. -/
theorem schedConst_add_eq (message : Spec.Message) (W : ℕ → ℕ) (h : SchedInit message W)
    (t : ℕ) (ht1 : 16 ≤ t) (ht2 : t < 64) :
    (if II2.s1Const t then 0 else lowerSigma1 (W (t - 2))) +
      (if II2.constW (t - 7) then 0 else W (t - 7)) +
      (if II2.s0Const t then 0 else lowerSigma0 (W (t - 15))) +
      (if II2.constW (t - 16) then 0 else W (t - 16)) +
      II2.schedConst t =
    lowerSigma1 (W (t - 2)) + W (t - 7) + lowerSigma0 (W (t - 15)) + W (t - 16) := by
  unfold II2.schedConst II2.s1Const II2.s0Const II2.constW
  have hs1 : t ≤ 17 → II2.wConst (t - 2) = W (t - 2) :=
    fun hle => wConst_eq_W_of_init message W h (t - 2) (by omega) (by omega)
  have hs0 : 21 ≤ t ∧ t ≤ 30 → II2.wConst (t - 15) = W (t - 15) :=
    fun hle => wConst_eq_W_of_init message W h (t - 15) (by omega) (by omega)
  have hc7 : 6 ≤ t - 7 ∧ t - 7 ≤ 15 → II2.wConst (t - 7) = W (t - 7) :=
    fun hle => wConst_eq_W_of_init message W h (t - 7) hle.1 hle.2
  have hc16 : 6 ≤ t - 16 ∧ t - 16 ≤ 15 → II2.wConst (t - 16) = W (t - 16) :=
    fun hle => wConst_eq_W_of_init message W h (t - 16) hle.1 hle.2
  split_ifs with h1 h2 h3 h4 <;> simp_all <;> omega

open Midnight.SHA256 in
/-- With a byte message, every schedule word fits in 32 bits. -/
theorem schedule_lt (message : Spec.Message) (hb : Spec.Bytes message) (W : ℕ → ℕ)
    (h : IsSchedule message W) : ∀ t, t < 64 → W t < 2 ^ 32 := by
  have hbyte : ∀ j, byteOf message j < 256 := by
    intro j
    by_cases hj : j < 24
    · rw [byteOf_eq _ _ hj]; exact hb ⟨j, hj⟩
    · simp [byteOf, Vector.getElem?_eq_none (show 24 ≤ j by omega)]
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases h16 : t < 16
    · rw [(schedInit_iff _ _).1 h.1 t h16]
      by_cases h6 : t < 6
      · simp only [wInit, h6, ite_true, msgWord, bytesToWord32BE]
        have := hbyte (4 * t); have := hbyte (4 * t + 1)
        have := hbyte (4 * t + 2); have := hbyte (4 * t + 3)
        omega
      · simp only [wInit, h6, ite_false, II2.wConst]
        split_ifs <;> omega
    · have hs := h.2 t (by omega) ht
      rw [SchedStep] at hs
      rw [hs]
      exact Nat.mod_lt _ (by omega)

/-! ## The challenge extractor and the prover hint -/

section Extractor
open Halo2 Midnight Midnight.SHA256 Midnight.SHA256.Semantics

theorem appendAssigned_next (program : WitgenIR F 1) (cells : Array WitnessCircuit.Cell)
    (cache : WitnessCircuit.Cache) (self : RegionIndex) :
    ((Inputs.appendAssigned program cells).run cache).nextRegionIndex self = self + 1 := rfl

theorem loop_output (items : List (WitgenIR F 1)) :
    ∀ (init : Array WitnessCircuit.Cell) (cache : WitnessCircuit.Cache) (self : RegionIndex),
    ((Inputs.loop items init cache).output self =
      (init ++ ((List.range items.length).map
        (fun i => (AssignedCell.of (self + i) 0 (⟨1⟩ : Column .advice) : AssignedCell F))).toArray, cache)) ∧
    (Inputs.loop items init cache).nextRegionIndex self = self + items.length := by
  induction items with
  | nil =>
    intro init cache self
    have h : Inputs.loop [] init = pure init := by
      unfold Inputs.loop; rw [List.forIn_nil]
    rw [h]
    exact ⟨by simp; rfl, rfl⟩
  | cons a l ih =>
    intro init cache self
    have hloop : Inputs.loop (a :: l) init =
        (Inputs.appendAssigned a init >>= fun s => Inputs.loop l s) :=
      WitnessBuild.forIn_yield_cons a l init Inputs.appendAssigned
    rw [hloop, WitnessBuild.bind_output, WitnessBuild.bind_nextRegionIndex]
    have h1 := Inputs.appendAssigned_output a init cache self
    have h2 := appendAssigned_next a init cache self
    simp only [StateT.run] at h1 h2
    rw [h1, h2]
    simp only
    obtain ⟨o, n⟩ := ih (init.push (AssignedCell.of self 0 (⟨1⟩ : Column .advice))) cache (self + 1)
    refine ⟨?_, ?_⟩
    · rw [o, List.length_cons, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
      have hf : (fun x : ℕ => (AssignedCell.of (self + x.succ) 0 (⟨1⟩ : Column .advice) : AssignedCell F)) =
          fun i => AssignedCell.of (self + 1 + i) 0 (⟨1⟩ : Column .advice) := by
        funext x
        show AssignedCell.of (self + (x + 1)) 0 _ = _
        rw [Nat.add_assoc, Nat.add_comm 1]
      rw [hf]
      congr 1
      apply Array.ext'
      simp only [Array.toList_append, Array.toList_push, List.append_assoc,
        List.cons_append, List.nil_append]
    · rw [n]; simp only [List.length_cons]
      exact (Nat.add_assoc self 1 l.length).trans (congrArg _ (Nat.add_comm 1 _))

open Challenge.Instances.MidnightSHA256Pareto in
theorem extract_getElem (input : Var Interface.Input F) (i₀ : RegionIndex) (env : Placed Environment F)
    (i : ℕ) (hi : i < 24) :
    (Interface.extract input i₀ env)[i] =
      (AssignedCell.eval env.place env.env
        (AssignedCell.of (i₀ + i) 0 (⟨1⟩ : Column .advice))).val := by
  unfold Interface.extract Preimage.extractedMessage Body.extractedMessage BodyInput.extractMessage
  rw [Vector.getElem_mapFinRange]
  unfold PrepareCircuit.cellValue
  have h := (loop_output Preimage.privatePrograms.toList #[] [] i₀).1
  have hs := Inputs.source_loop Preimage.privatePrograms
  rw [hs]
  rw [h]
  have hl : Preimage.privatePrograms.toList.length = 24 := by simp
  simp only [hl]
  rw [Array.empty_append, getElem!_pos _ _ (by simpa using hi), List.getElem_toArray,
    List.getElem_map, List.getElem_range]

open Challenge.Instances.MidnightSHA256Pareto in
/-- The extracted message, entry by entry, in the exact form the unfolding gives:
advice column 1 at row `place (i₀ + i) + 0` (the row-0 cell of region `i₀ + i`). -/
theorem extract_getElem_advice (input : Var Interface.Input F) (i₀ : RegionIndex)
    (env : Placed Environment F) (i : ℕ) (hi : i < 24) :
    (Interface.extract input i₀ env)[i] =
      (env.env.advice (⟨1⟩ : Column .advice) ((env.place (i₀ + i) + 0 : ℕ) : ℤ)).val :=
  extract_getElem input i₀ env i hi

open Challenge.Instances.MidnightSHA256Pareto in
theorem extract_eq_ofFn (input : Var Interface.Input F) (i₀ : RegionIndex)
    (env : Placed Environment F) :
    Interface.extract input i₀ env =
      Vector.ofFn (fun i : Fin 24 =>
        (env.env.advice (⟨1⟩ : Column .advice) ((env.place (i₀ + i.val) + 0 : ℕ) : ℤ)).val) := by
  apply Vector.ext
  intro i hi
  rw [extract_getElem_advice input i₀ env i hi, Vector.getElem_ofFn]

/-- Prover side: entry `i` of the hint message is the value of the first output of
`Preimage.privatePrograms[i]` evaluated in the (placed) prover environment. -/
theorem hintMessage_getElem (env : Placed ProverEnvironment F) (i : Fin 24) :
    (Preimage.hintMessage env.env.hint)[i] =
      (((Preimage.privatePrograms[i]).eval env)[0]).val := by
  rw [Preimage.privatePrograms_eval]
  simp [Preimage.hintMessage]

/-- The same, in terms of the hint row itself (`hintFields hint = (hint hintKey 24)[0]?.getD 0`). -/
theorem hintMessage_getElem_hintFields (hint : ProverHint F) (i : Fin 24) :
    (Preimage.hintMessage hint)[i] = ((Preimage.hintFields hint)[i]).val := by
  simp [Preimage.hintMessage]

theorem hintMessage_eq_ofFn (env : Placed ProverEnvironment F) :
    Preimage.hintMessage env.env.hint =
      Vector.ofFn (fun i : Fin 24 => (((Preimage.privatePrograms[i]).eval env)[0]).val) := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact hintMessage_getElem env ⟨i, hi⟩

end Extractor

open Midnight.SHA256 in
/-- Honest-prover direction: the computed `Wfn`, `Afn`, `Efn` satisfy the predicates, hence give
the digest words. -/
theorem hashWords_eq_honest (message : Spec.Message) :
    Spec.hashWords message =
      Vector.ofFn (fun k : Fin 8 => outWord (Afn message) (Efn message) k) :=
  hashWords_eq message (Wfn message) (Afn message) (Efn message) (Wfn_isSchedule message)
    (honest_isTrace message 64)

end II2.Spec
