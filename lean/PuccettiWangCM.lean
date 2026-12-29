/-
Formalisation of Lemma 1 and exact rational counterexample evaluations for
Puccetti and Wang (2015), "Extremal Dependence Concepts", Statistical Science
30(4), pp. 485-517, arXiv:1512.03232, Section 5, Open Question (i).

Companion to PROOF.md and verify_exact.py.
Pure Lean 4 core (no Mathlib imports, zero sorry, zero admit, zero native_decide).
-/

namespace PuccettiWangCM

/-! ## Section 1: Universal 3-variable dual witness Phi_{a,b,L} over Int (cleared denominators) -/

/-- Scaled dual witness `(a * L) * Phi_{a,b,L}(v)` over `Int`.
    For `0 < a <= b` and `0 < L`, `phiScaled a b L v` takes values in `[-a*L, 2*a*L]`. -/
def phiScaled (a b L v : Int) : Int :=
  if v ≤ -2 * b - L then -a * L
  else if v < -2 * b then 2 * a * L + 3 * a * (v + 2 * b)
  else if v ≤ -2 * a then 2 * a * L
  else if v < a then -L * v
  else if v ≤ b then -a * L
  else if v < b + L then -a * L + 3 * a * (v - b)
  else 2 * a * L

private theorem int_mul3_comm (a x : Int) : 3 * a * x = x * (3 * a) :=
  Int.mul_comm (3 * a) x

private theorem int_lin_id1 (a b L v : Int) :
    2 * a * L + 3 * a * (v + 2 * b) + a * L = 3 * a * (v + 2 * b + L) := by
  have h1 : 3 * a * (v + 2 * b + L) = 3 * a * (v + 2 * b) + 3 * a * L :=
    Int.mul_add (3 * a) (v + 2 * b) L
  have h2 : 2 * a * L + a * L = 3 * a * L := by
    have : 2 * (a * L) + 1 * (a * L) = (2 + 1) * (a * L) := (Int.add_mul 2 1 (a * L)).symm
    have h2a : 2 * a * L = 2 * (a * L) := Int.mul_assoc 2 a L
    have h3a : 3 * a * L = 3 * (a * L) := Int.mul_assoc 3 a L
    omega
  omega

private theorem int_neg_mul_eq (x y : Int) : -x * y = -(x * y) := Int.neg_mul x y

theorem phiScaled_lower (a b L v : Int) (ha : 0 < a) (_hab : a ≤ b) (hL : 0 < L) :
    -a * L ≤ phiScaled a b L v := by
  unfold phiScaled
  have haL : 0 < a * L := Int.mul_pos ha hL
  have hneg : -a * L = -(a * L) := Int.neg_mul a L
  have h2aL : 2 * a * L = 2 * (a * L) := Int.mul_assoc 2 a L
  split
  · exact Int.le_refl _
  · split
    · rename_i h1 _
      have hmul : 0 ≤ 3 * a * (v + 2 * b + L) :=
        Int.mul_nonneg (by omega) (by omega)
      have hid := int_lin_id1 a b L v
      omega
    · split
      · omega
      · split
        · rename_i _ _ _ h4
          have hmul : L * v ≤ L * a := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          have hcomm : L * a = a * L := Int.mul_comm L a
          have hnl : -L * v = -(L * v) := Int.neg_mul L v
          omega
        · split
          · exact Int.le_refl _
          · split
            · rename_i _ _ _ _ h5 _
              have hmul : 0 ≤ 3 * a * (v - b) :=
                Int.mul_nonneg (by omega) (by omega)
              omega
            · omega

theorem phiScaled_upper (a b L v : Int) (ha : 0 < a) (_hab : a ≤ b) (hL : 0 < L) :
    phiScaled a b L v ≤ 2 * a * L := by
  unfold phiScaled
  have haL : 0 < a * L := Int.mul_pos ha hL
  have hneg : -a * L = -(a * L) := Int.neg_mul a L
  have h2aL : 2 * a * L = 2 * (a * L) := Int.mul_assoc 2 a L
  split
  · omega
  · split
    · rename_i _ h2
      have hmul : 3 * a * (v + 2 * b) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    · split
      · exact Int.le_refl _
      · split
        · rename_i _ _ h3 _
          have hmul : L * (-2 * a) ≤ L * v := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          have heq : L * (-2 * a) = -(2 * (a * L)) := by
            have h1 : L * (-2 * a) = -(2 * (L * a)) := by
              rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm L 2, Int.mul_assoc]
            rw [h1, Int.mul_comm L a]
          have hnl : -L * v = -(L * v) := Int.neg_mul L v
          omega
        · split
          · omega
          · split
            · rename_i _ _ _ _ _ h6
              have hmul : 3 * a * (v - b) ≤ 3 * a * L :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              have h3aL : 3 * a * L = 3 * (a * L) := Int.mul_assoc 3 a L
              omega
            · exact Int.le_refl _

/-- Ordered case of Lemma 1 for `phiScaled`: for `0 < a <= b`, `0 < L`, `v1 <= v2 <= v3`,
    and `v1 + v2 + v3 = 0`, we have `phiScaled v1 + phiScaled v2 + phiScaled v3 >= 0`. -/
theorem phiScaled_sum_nonneg_ordered (a b L v1 v2 v3 : Int)
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L)
    (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (hsum : v1 + v2 + v3 = 0) :
    0 ≤ phiScaled a b L v1 + phiScaled a b L v2 + phiScaled a b L v3 := by
  have hlo1 := phiScaled_lower a b L v1 ha hab hL
  have hlo2 := phiScaled_lower a b L v2 ha hab hL
  have hlo3 := phiScaled_lower a b L v3 ha hab hL
  have haL : 0 < a * L := Int.mul_pos ha hL
  have hneg : -a * L = -(a * L) := Int.neg_mul a L
  have h2aL : 2 * a * L = 2 * (a * L) := Int.mul_assoc 2 a L
  have h3aL : 3 * a * L = 3 * (a * L) := Int.mul_assoc 3 a L
  -- If any point attains the maximum 2*a*L, the sum is nonnegative.
  by_cases hm1 : phiScaled a b L v1 = 2 * a * L
  · omega
  by_cases hm2 : phiScaled a b L v2 = 2 * a * L
  · omega
  by_cases hm3 : phiScaled a b L v3 = 2 * a * L
  · omega
  -- Helper: a point not equal to 2*a*L lies in I1 ∪ I2 ∪ I3 ∪ I4.
  have hregion : ∀ v : Int, phiScaled a b L v ≠ 2 * a * L →
      v < -2 * b ∨ (-2 * a < v ∧ v < a) ∨ (a ≤ v ∧ v ≤ b) ∨ (b < v ∧ v < b + L) := by
    intro v hv
    by_cases c1 : v < -2 * b
    · exact Or.inl c1
    by_cases c2 : v ≤ -2 * a
    · exfalso; apply hv; unfold phiScaled
      split
      · omega
      · simp
    by_cases c3 : v < a
    · exact Or.inr (Or.inl ⟨by omega, c3⟩)
    by_cases c4 : v ≤ b
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, c4⟩))
    by_cases c5 : v < b + L
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, c5⟩))
    · exfalso; apply hv; unfold phiScaled
      have e1 : ¬ v ≤ -2 * b - L := by omega
      simp [e1, c1, c2, c3, c4, c5]
  have hr1 := hregion v1 hm1
  have hr2 := hregion v2 hm2
  have hr3 := hregion v3 hm3
  -- Helper: on I2 ∪ I3 ∪ I4, phiScaled v >= -L * v.
  have hge_negLv : ∀ v : Int,
      ((-2 * a < v ∧ v < a) ∨ (a ≤ v ∧ v ≤ b) ∨ (b < v ∧ v < b + L)) →
      -L * v ≤ phiScaled a b L v := by
    intro v hv
    rcases hv with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
    · unfold phiScaled
      have e1 : ¬ v ≤ -2 * b - L := by omega
      have e2 : ¬ v < -2 * b := by omega
      have e3 : ¬ v ≤ -2 * a := by omega
      simp [e1, e2, e3, hr]
    · unfold phiScaled
      have e1 : ¬ v ≤ -2 * b - L := by omega
      have e2 : ¬ v < -2 * b := by omega
      have e3 : ¬ v ≤ -2 * a := by omega
      have e4 : ¬ v < a := by omega
      simp [e1, e2, e3, e4, hr]
      have hmul : L * a ≤ L * v := Int.mul_le_mul_of_nonneg_left hl (by omega)
      have hcomm : L * a = a * L := Int.mul_comm L a
      have hnl : -L * v = -(L * v) := Int.neg_mul L v
      omega
    · unfold phiScaled
      have e1 : ¬ v ≤ -2 * b - L := by omega
      have e2 : ¬ v < -2 * b := by omega
      have e3 : ¬ v ≤ -2 * a := by omega
      have e4 : ¬ v < a := by omega
      have e5 : ¬ v ≤ b := by omega
      simp [e1, e2, e3, e4, e5, hr]
      have hmul : L * a ≤ L * v := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hcomm : L * a = a * L := Int.mul_comm L a
      have hmul3 : 0 ≤ 3 * a * (v - b) := Int.mul_nonneg (by omega) (by omega)
      have hnl : -L * v = -(L * v) := Int.neg_mul L v
      omega
  -- Helper: on I1, phiScaled v >= 2*a*L + 3*a*(v + 2*b).
  have hge_I1 : ∀ v : Int, v < -2 * b →
      2 * a * L + 3 * a * (v + 2 * b) ≤ phiScaled a b L v := by
    intro v hv
    unfold phiScaled
    by_cases c : v ≤ -2 * b - L
    · simp [c]
      have hmul : 3 * a * (v + 2 * b + L) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have hid := int_lin_id1 a b L v
      omega
    · simp [c, hv]
  -- Helper: on I4, phiScaled v = -a*L + 3*a*(v - b).
  have heq_I4 : ∀ v : Int, b < v → v < b + L →
      phiScaled a b L v = -a * L + 3 * a * (v - b) := by
    intro v hl hr
    unfold phiScaled
    have e1 : ¬ v ≤ -2 * b - L := by omega
    have e2 : ¬ v < -2 * b := by omega
    have e3 : ¬ v ≤ -2 * a := by omega
    have e4 : ¬ v < a := by omega
    have e5 : ¬ v ≤ b := by omega
    simp [e1, e2, e3, e4, e5, hr]
  -- Case split on v1 ∈ I1 or I2 (v1 <= 0 excludes I3 and I4).
  rcases hr1 with h1_I1 | h1_I2 | h1_I3 | h1_I4
  · -- Case 2: v1 ∈ I1, so v1 < -2*b. Thus v2 + v3 > 2*b, so v3 > b, hence v3 ∈ I4.
    have h3_I4 : b < v3 ∧ v3 < b + L := by
      rcases hr3 with h | h | h | h
      · omega
      · omega
      · omega
      · exact h
    have hp3 := heq_I4 v3 h3_I4.1 h3_I4.2
    rcases hr2 with h2_I1 | h2_I2 | h2_I3 | h2_I4
    · -- Subcase 2a: v2 ∈ I1. Then v1 > -2*b - L and v2 > -2*b - L.
      have hv1_gt : -2 * b - L < v1 := by omega
      have hv2_gt : -2 * b - L < v2 := by omega
      have hp1 : phiScaled a b L v1 = 2 * a * L + 3 * a * (v1 + 2 * b) := by
        unfold phiScaled
        have e1 : ¬ v1 ≤ -2 * b - L := by omega
        simp [e1, h1_I1]
      have hp2 : phiScaled a b L v2 = 2 * a * L + 3 * a * (v2 + 2 * b) := by
        unfold phiScaled
        have e1 : ¬ v2 ≤ -2 * b - L := by omega
        simp [e1, h2_I1]
      have hlin : (v1 + 2 * b) + (v2 + 2 * b) + (v3 - b) = 3 * b := by omega
      have hmul : 3 * a * (v1 + 2 * b) + 3 * a * (v2 + 2 * b) + 3 * a * (v3 - b) =
          9 * (a * b) := by
        have h1 : 3 * a * ((v1 + 2 * b) + (v2 + 2 * b) + (v3 - b)) =
            3 * a * (v1 + 2 * b) + 3 * a * (v2 + 2 * b) + 3 * a * (v3 - b) := by
          rw [Int.mul_add, Int.mul_add]
        rw [← h1, hlin, Int.mul_assoc 3 a (3 * b), ← Int.mul_assoc a 3 b,
            Int.mul_comm a 3, Int.mul_assoc 3 a b, ← Int.mul_assoc 3 3 (a * b)]
        rfl
      have hab0 : 0 ≤ a * b := Int.mul_nonneg (by omega) (by omega)
      omega
    · -- Subcase 2b (v2 ∈ I2): v2 <= b.
      have hp1 := hge_I1 v1 h1_I1
      have hlin : (v1 + 2 * b) + (v3 - b) = b - v2 := by omega
      have hmul : 3 * a * (v1 + 2 * b) + 3 * a * (v3 - b) = 3 * a * (b - v2) := by
        rw [← Int.mul_add, hlin]
      have hnonneg : 0 ≤ 3 * a * (b - v2) := Int.mul_nonneg (by omega) (by omega)
      omega
    · -- Subcase 2b (v2 ∈ I3): v2 <= b.
      have hp1 := hge_I1 v1 h1_I1
      have hlin : (v1 + 2 * b) + (v3 - b) = b - v2 := by omega
      have hmul : 3 * a * (v1 + 2 * b) + 3 * a * (v3 - b) = 3 * a * (b - v2) := by
        rw [← Int.mul_add, hlin]
      have hnonneg : 0 ≤ 3 * a * (b - v2) := Int.mul_nonneg (by omega) (by omega)
      omega
    · -- Subcase 2c: v2 ∈ I4.
      have hp2 := heq_I4 v2 h2_I4.1 h2_I4.2
      by_cases hv1_gt : -2 * b - L < v1
      · have hp1 : phiScaled a b L v1 = 2 * a * L + 3 * a * (v1 + 2 * b) := by
          unfold phiScaled
          have e1 : ¬ v1 ≤ -2 * b - L := by omega
          simp [e1, h1_I1]
        have hlin : (v1 + 2 * b) + (v2 - b) + (v3 - b) = 0 := by omega
        have hmul : 3 * a * (v1 + 2 * b) + 3 * a * (v2 - b) + 3 * a * (v3 - b) = 0 := by
          have h1 : 3 * a * ((v1 + 2 * b) + (v2 - b) + (v3 - b)) =
              3 * a * (v1 + 2 * b) + 3 * a * (v2 - b) + 3 * a * (v3 - b) := by
            rw [Int.mul_add, Int.mul_add]
          rw [← h1, hlin, Int.mul_zero]
        omega
      · have hv1_le : v1 ≤ -2 * b - L := by omega
        have hp1 : phiScaled a b L v1 = -a * L := by
          unfold phiScaled; simp [hv1_le]
        have hlin : L ≤ (v2 - b) + (v3 - b) := by omega
        have hmul : 3 * a * L ≤ 3 * a * (v2 - b) + 3 * a * (v3 - b) := by
          rw [← Int.mul_add]
          exact Int.mul_le_mul_of_nonneg_left hlin (by omega)
        omega
  · -- Case 1: v1 ∈ I2. Then v2, v3 >= v1 > -2*a, so v2, v3 ∈ I2 ∪ I3 ∪ I4.
    have hp1 := hge_negLv v1 (Or.inl h1_I2)
    have h2_ge : (-2 * a < v2 ∧ v2 < a) ∨ (a ≤ v2 ∧ v2 ≤ b) ∨ (b < v2 ∧ v2 < b + L) := by
      rcases hr2 with h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h3_ge : (-2 * a < v3 ∧ v3 < a) ∨ (a ≤ v3 ∧ v3 ≤ b) ∨ (b < v3 ∧ v3 < b + L) := by
      rcases hr3 with h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hp2 := hge_negLv v2 h2_ge
    have hp3 := hge_negLv v3 h3_ge
    have hmul : -L * v1 + (-L * v2) + (-L * v3) = 0 := by
      rw [← Int.mul_add, ← Int.mul_add, hsum, Int.mul_zero]
    omega
  · omega
  · omega

/-- Full Lemma 1 for `phiScaled` (arbitrary order of `v1, v2, v3`). -/
theorem phiScaled_sum_nonneg (a b L v1 v2 v3 : Int)
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L)
    (hsum : v1 + v2 + v3 = 0) :
    0 ≤ phiScaled a b L v1 + phiScaled a b L v2 + phiScaled a b L v3 := by
  by_cases h12 : v1 ≤ v2
  · by_cases h23 : v2 ≤ v3
    · exact phiScaled_sum_nonneg_ordered a b L v1 v2 v3 ha hab hL h12 h23 hsum
    · by_cases h13 : v1 ≤ v3
      · have h := phiScaled_sum_nonneg_ordered a b L v1 v3 v2 ha hab hL h13 (by omega) (by omega)
        omega
      · have h := phiScaled_sum_nonneg_ordered a b L v3 v1 v2 ha hab hL (by omega) h12 (by omega)
        omega
  · by_cases h13 : v1 ≤ v3
    · have h := phiScaled_sum_nonneg_ordered a b L v2 v1 v3 ha hab hL (by omega) h13 (by omega)
      omega
    · by_cases h23 : v2 ≤ v3
      · have h := phiScaled_sum_nonneg_ordered a b L v2 v3 v1 ha hab hL h23 (by omega) (by omega)
        omega
      · have h := phiScaled_sum_nonneg_ordered a b L v3 v2 v1 ha hab hL (by omega) (by omega) (by omega)
        omega

/-! ## Section 2: Lemma 1 for `Phi_{a,b,L}` over `Rat` -/

section RatHelpers

private theorem r_add_div (a b c : Rat) : a / c + b / c = (a + b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem r_sub_div (a b c : Rat) : a / c - b / c = (a - b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.add_mul, Rat.neg_mul]

private theorem r_neg_div (a b : Rat) : -(a / b) = (-a) / b := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

private theorem r_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem r_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel a ha]

private theorem r_mul_right_inj {a b c : Rat} (hc : c ≠ 0) : a * c = b * c → a = b := by
  intro h
  have := congrArg (· * c⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one, Rat.mul_one] at this
  exact this

private theorem r_mul_inv (a b : Rat) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, Rat.zero_mul, Rat.inv_zero, Rat.mul_zero]
  by_cases hb : b = 0
  · rw [hb, Rat.mul_zero, Rat.inv_zero, Rat.zero_mul]
  have hab : a * b ≠ 0 := by
    intro h
    have := congrArg (· * b⁻¹) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.zero_mul] at this
    exact ha this
  apply r_mul_right_inj hab
  rw [Rat.inv_mul_cancel (a * b) hab]
  rw [Rat.mul_assoc, ← Rat.mul_assoc (a⁻¹) a b, Rat.inv_mul_cancel a ha, Rat.one_mul,
      Rat.inv_mul_cancel b hb]

private theorem r_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, r_mul_inv]
  rw [Rat.mul_assoc a (b⁻¹) (c * d⁻¹), Rat.mul_comm (b⁻¹) (c * d⁻¹),
      Rat.mul_assoc c (d⁻¹) (b⁻¹), Rat.mul_comm (d⁻¹) (b⁻¹), ← Rat.mul_assoc]

private theorem r_mul_div_cancel_r {a b : Rat} (hb : b ≠ 0) : a * b / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem r_div_mul_cancel_r {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem r_mul_div_mul_right {a b c : Rat} (hc : c ≠ 0) : (a * c) / (b * c) = a / b := by
  rw [← r_div_mul_div, r_div_self hc, Rat.mul_one]

private theorem r_mul_div_mul_left {a b c : Rat} (hc : c ≠ 0) : (c * a) / (c * b) = a / b := by
  rw [Rat.mul_comm c a, Rat.mul_comm c b, r_mul_div_mul_right hc]

private theorem r_inv_div (a b : Rat) : (a / b)⁻¹ = b / a := by
  rw [Rat.div_def, r_mul_inv, Rat.inv_inv, ← Rat.div_def]

private theorem r_natCast_eq_intCast (n : Nat) : (n : Rat) = ((n : Int) : Rat) := by
  rw [Rat.intCast_natCast]

private theorem r_not_le_of_lt {a b : Rat} (h : a < b) : ¬ b ≤ a := by
  exact fun hle => Rat.not_le.mpr h hle

private theorem r_le_of_not_lt {a b : Rat} (h : ¬ a < b) : b ≤ a := by
  exact Rat.not_lt.mp h

private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at h1 h2 ⊢
  exact ⟨Rat.le_trans h1.1 h2.1, fun he => h1.2 (Rat.le_antisymm h1.1 (by rw [he]; exact h2.1))⟩

private theorem r_inv_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, Rat.inv_zero]; exact Rat.le_refl
  · have hpos : 0 < a := Rat.lt_of_le_of_ne h (Ne.symm h0)
    exact Rat.le_of_lt (Rat.inv_pos.mpr hpos)

private theorem r_num_div_den (x : Rat) : x = (x.num : Rat) / (x.den : Rat) := by
  rw [r_natCast_eq_intCast, ← Rat.divInt_eq_div]
  change x = Rat.divInt x.num x.den
  rw [Rat.divInt_ofNat]
  cases x with
  | mk' n d hd hred =>
    simp [mkRat, Rat.normalize, hd, hred]

private theorem r_intCast_ne_zero {x : Int} (hx : x ≠ 0) : (x : Rat) ≠ 0 := by
  intro h
  exact hx (Rat.intCast_inj.mp (by rw [h, Rat.intCast_zero]))

end RatHelpers

/-- The universal 3-variable dual witness `Phi_{a,b,L} : Rat -> Rat`. -/
def phi (a b L v : Rat) : Rat :=
  if v ≤ -2 * b - L then -1
  else if v < -2 * b then 2 + (3 / L) * (v + 2 * b)
  else if v ≤ -2 * a then 2
  else if v < a then -v / a
  else if v ≤ b then -1
  else if v < b + L then -1 + (3 / L) * (v - b)
  else 2

/-- Scaling identity: for any positive integer `D`, scaling all arguments of `phi` by `1/D`
    equals `phiScaled / (a * L)`. -/
theorem phi_div_eq_phiScaled (a b L v D : Int)
    (ha : 0 < a) (hL : 0 < L) (hD : 0 < D) :
    phi ((a : Rat) / D) ((b : Rat) / D) ((L : Rat) / D) ((v : Rat) / D) =
      ((phiScaled a b L v : Int) : Rat) / (((a * L : Int) : Rat)) := by
  have hD_pos : (0 : Rat) < (D : Rat) := Rat.intCast_lt_intCast.mpr hD
  have hD_ne : (D : Rat) ≠ 0 := r_intCast_ne_zero (by omega)
  have ha_ne : (a : Rat) ≠ 0 := r_intCast_ne_zero (by omega)
  have hL_ne : (L : Rat) ≠ 0 := r_intCast_ne_zero (by omega)
  have haL_ne : ((a * L : Int) : Rat) ≠ 0 := r_intCast_ne_zero (by
    have : 0 < a * L := Int.mul_pos ha hL; omega)
  have hdiv_le : ∀ x y : Int, ((x : Rat) / D ≤ (y : Rat) / D) ↔ x ≤ y := by
    intro x y
    constructor
    · intro h
      have h1 : (x : Rat) / D * D ≤ (y : Rat) / D * D :=
        Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hD_pos)
      rw [r_div_mul_cancel_r hD_ne, r_div_mul_cancel_r hD_ne] at h1
      exact Rat.intCast_le_intCast.mp h1
    · intro h
      have h1 : (x : Rat) ≤ (y : Rat) := Rat.intCast_le_intCast.mpr h
      have hinv : (0 : Rat) ≤ (D : Rat)⁻¹ := r_inv_nonneg (Rat.le_of_lt hD_pos)
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_right h1 hinv
  have hdiv_lt : ∀ x y : Int, ((x : Rat) / D < (y : Rat) / D) ↔ x < y := by
    intro x y
    constructor
    · intro h
      by_cases hxy : x < y
      · exact hxy
      · have hyx : y ≤ x := by omega
        exact False.elim (r_not_le_of_lt h ((hdiv_le y x).mpr hyx))
    · intro h
      by_cases hxy : (x : Rat) / D < (y : Rat) / D
      · exact hxy
      · have := (hdiv_le y x).mp (r_le_of_not_lt hxy)
        omega
  have hdiv_add : ∀ x y : Int, (x : Rat) / D + (y : Rat) / D = ((x + y : Int) : Rat) / D := by
    intro x y; rw [r_add_div, ← Rat.intCast_add]
  have hdiv_sub : ∀ x y : Int, (x : Rat) / D - (y : Rat) / D = ((x - y : Int) : Rat) / D := by
    intro x y; rw [r_sub_div, ← Rat.intCast_sub]
  have hdiv_mul_int : ∀ (k x : Int), (k : Rat) * ((x : Rat) / D) = ((k * x : Int) : Rat) / D := by
    intro k x; rw [r_mul_div_assoc, ← Rat.intCast_mul]
  have hdiv_div : ∀ x y : Int, ((x : Rat) / D) / ((y : Rat) / D) = (x : Rat) / (y : Rat) := by
    intro x y
    rw [Rat.div_def, r_inv_div, r_div_mul_div, Rat.mul_comm (D : Rat) (y : Rat),
        r_mul_div_mul_right hD_ne]
  have h2eq : (2 : Rat) = ((2 : Int) : Rat) := rfl
  have hm2eq : (-2 : Rat) = ((-2 : Int) : Rat) := rfl
  have h3_div : (3 : Rat) / ((L : Rat) / D) = ((3 * D : Int) : Rat) / (L : Rat) := by
    rw [Rat.div_def, r_inv_div, r_mul_div_assoc]
    have h3 : (3 : Rat) = ((3 : Int) : Rat) := rfl
    rw [h3, ← Rat.intCast_mul]
  have hslope_term : ∀ w : Int,
      ((3 * D : Int) : Rat) / (L : Rat) * ((w : Rat) / D) =
      ((3 * a * w : Int) : Rat) / ((a * L : Int) : Rat) := by
    intro w
    rw [r_div_mul_div]
    have hnum : ((3 * D : Int) : Rat) * (w : Rat) = ((3 * w : Int) : Rat) * (D : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_mul, Rat.mul_assoc, Rat.mul_comm (D : Rat) (w : Rat),
          ← Rat.mul_assoc]
    rw [hnum, r_mul_div_mul_right hD_ne, ← r_mul_div_mul_left ha_ne,
        ← Rat.intCast_mul, ← Rat.intCast_mul]
    have : a * (3 * w) = 3 * a * w := by
      rw [← Int.mul_assoc, Int.mul_comm a 3]
    rw [this]
  have hbL : (-2 : Rat) * ((b : Rat) / D) - (L : Rat) / D = ((-2 * b - L : Int) : Rat) / D := by
    rw [hm2eq, hdiv_mul_int, hdiv_sub]
  have hb2 : (-2 : Rat) * ((b : Rat) / D) = ((-2 * b : Int) : Rat) / D := by
    rw [hm2eq, hdiv_mul_int]
  have ha2 : (-2 : Rat) * ((a : Rat) / D) = ((-2 * a : Int) : Rat) / D := by
    rw [hm2eq, hdiv_mul_int]
  have hbLp : (b : Rat) / D + (L : Rat) / D = ((b + L : Int) : Rat) / D := hdiv_add b L
  have h2_frac : (2 : Rat) = ((2 * a * L : Int) : Rat) / ((a * L : Int) : Rat) := by
    have heq : ((2 * a * L : Int) : Rat) = (2 : Rat) * ((a * L : Int) : Rat) := by
      rw [Int.mul_assoc, Rat.intCast_mul]; rfl
    rw [heq, r_mul_div_cancel_r haL_ne]
  have hm1_frac : (-1 : Rat) = ((-a * L : Int) : Rat) / ((a * L : Int) : Rat) := by
    rw [Int.neg_mul, Rat.intCast_neg, ← r_neg_div, r_div_self haL_ne]
  unfold phi phiScaled
  rw [hbL, hb2, ha2, hbLp]
  simp only [hdiv_le, hdiv_lt]
  split
  · exact hm1_frac
  · split
    · have hvb : (v : Rat) / D + (2 : Rat) * ((b : Rat) / D) = ((v + 2 * b : Int) : Rat) / D := by
        rw [h2eq, hdiv_mul_int, hdiv_add]
      rw [hvb, h3_div, hslope_term, h2_frac, r_add_div, ← Rat.intCast_add]
    · split
      · exact h2_frac
      · split
        · rw [r_neg_div, ← Rat.intCast_neg, hdiv_div (-v) a, ← r_mul_div_mul_right hL_ne,
              ← Rat.intCast_mul, ← Rat.intCast_mul]
          have : -v * L = -L * v := by
            rw [Int.neg_mul, Int.neg_mul, Int.mul_comm]
          rw [this]
        · split
          · exact hm1_frac
          · split
            · rw [hdiv_sub v b, h3_div, hslope_term, hm1_frac, r_add_div, ← Rat.intCast_add]
            · exact h2_frac

/-- Lemma 1 over `Rat`: for all `0 < a <= b`, `L > 0`, and `v1 + v2 + v3 = 0`,
    `phi a b L v1 + phi a b L v2 + phi a b L v3 >= 0`. -/
theorem phi_sum_nonneg (a b L v1 v2 v3 : Rat)
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L)
    (hsum : v1 + v2 + v3 = 0) :
    0 ≤ phi a b L v1 + phi a b L v2 + phi a b L v3 := by
  let D : Nat := a.den * b.den * L.den * v1.den * v2.den * v3.den
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      a.den_pos b.den_pos) L.den_pos) v1.den_pos) v2.den_pos) v3.den_pos
  have hDI_pos : (0 : Int) < (D : Int) := by omega
  have hDR_pos : (0 : Rat) < (D : Rat) := by
    rw [r_natCast_eq_intCast]; exact Rat.intCast_lt_intCast.mpr hDI_pos
  have hD_ne : (D : Rat) ≠ 0 := by
    rw [r_natCast_eq_intCast]; exact r_intCast_ne_zero (by omega)
  let aN : Int := a.num * (D / a.den : Nat)
  let bN : Int := b.num * (D / b.den : Nat)
  let LN : Int := L.num * (D / L.den : Nat)
  let v1N : Int := v1.num * (D / v1.den : Nat)
  let v2N : Int := v2.num * (D / v2.den : Nat)
  let v3N : Int := v3.num * (D / v3.den : Nat)
  have hrep : ∀ (x : Rat), x.den ∣ D → x = ((x.num * (D / x.den : Nat) : Int) : Rat) / (D : Rat) := by
    intro x hdiv
    have hmul : x.den * (D / x.den) = D := Nat.mul_div_cancel' hdiv
    have hq_ne : ((D / x.den : Nat) : Rat) ≠ 0 := by
      rw [r_natCast_eq_intCast]
      apply r_intCast_ne_zero
      intro hq0
      have : D / x.den = 0 := by omega
      rw [this, Nat.mul_zero] at hmul
      omega
    have hD_eq : (D : Rat) = (x.den : Rat) * ((D / x.den : Nat) : Rat) := by
      rw [← Rat.natCast_mul, hmul]
    calc
      x = (x.num : Rat) / (x.den : Rat) := r_num_div_den x
      _ = ((x.num : Rat) * ((D / x.den : Nat) : Rat)) / ((x.den : Rat) * ((D / x.den : Nat) : Rat)) :=
        (r_mul_div_mul_right hq_ne).symm
      _ = ((x.num * (D / x.den : Nat) : Int) : Rat) / (D : Rat) := by
        rw [← hD_eq, Rat.intCast_mul, ← r_natCast_eq_intCast]
  have hd_a : a.den ∣ D := ⟨b.den * L.den * v1.den * v2.den * v3.den, by simp [D, Nat.mul_assoc]⟩
  have hd_b : b.den ∣ D := ⟨a.den * L.den * v1.den * v2.den * v3.den, by
    simp [D, Nat.mul_comm, Nat.mul_left_comm]⟩
  have hd_L : L.den ∣ D := ⟨a.den * b.den * v1.den * v2.den * v3.den, by
    simp [D, Nat.mul_comm, Nat.mul_left_comm]⟩
  have hd_v1 : v1.den ∣ D := ⟨a.den * b.den * L.den * v2.den * v3.den, by
    simp [D, Nat.mul_comm, Nat.mul_left_comm]⟩
  have hd_v2 : v2.den ∣ D := ⟨a.den * b.den * L.den * v1.den * v3.den, by
    simp [D, Nat.mul_comm, Nat.mul_left_comm]⟩
  have hd_v3 : v3.den ∣ D := ⟨a.den * b.den * L.den * v1.den * v2.den, by
    simp [D, Nat.mul_comm, Nat.mul_left_comm]⟩
  have ha_eq : a = (aN : Rat) / ((D : Int) : Rat) := by rw [← r_natCast_eq_intCast]; exact hrep a hd_a
  have hb_eq : b = (bN : Rat) / ((D : Int) : Rat) := by rw [← r_natCast_eq_intCast]; exact hrep b hd_b
  have hL_eq : L = (LN : Rat) / ((D : Int) : Rat) := by rw [← r_natCast_eq_intCast]; exact hrep L hd_L
  have hv1_eq : v1 = (v1N : Rat) / ((D : Int) : Rat) := by rw [← r_natCast_eq_intCast]; exact hrep v1 hd_v1
  have hv2_eq : v2 = (v2N : Rat) / ((D : Int) : Rat) := by rw [← r_natCast_eq_intCast]; exact hrep v2 hd_v2
  have hv3_eq : v3 = (v3N : Rat) / ((D : Int) : Rat) := by rw [← r_natCast_eq_intCast]; exact hrep v3 hd_v3
  have haN_pos : 0 < aN := by
    rw [ha_eq] at ha
    have h1 : (0 : Rat) * D < (aN : Rat) / D * D :=
      Rat.mul_lt_mul_of_pos_right ha hDR_pos
    rw [Rat.zero_mul, r_div_mul_cancel_r hD_ne] at h1
    exact Rat.intCast_lt_intCast.mp h1
  have hLN_pos : 0 < LN := by
    rw [hL_eq] at hL
    have h1 : (0 : Rat) * D < (LN : Rat) / D * D :=
      Rat.mul_lt_mul_of_pos_right hL hDR_pos
    rw [Rat.zero_mul, r_div_mul_cancel_r hD_ne] at h1
    exact Rat.intCast_lt_intCast.mp h1
  have haNbN : aN ≤ bN := by
    rw [ha_eq, hb_eq] at hab
    have h1 : (aN : Rat) / D * D ≤ (bN : Rat) / D * D :=
      Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt hDR_pos)
    rw [r_div_mul_cancel_r hD_ne, r_div_mul_cancel_r hD_ne] at h1
    exact Rat.intCast_le_intCast.mp h1
  have hsumN : v1N + v2N + v3N = 0 := by
    rw [hv1_eq, hv2_eq, hv3_eq] at hsum
    have h1 : ((v1N : Rat) / D + (v2N : Rat) / D + (v3N : Rat) / D) * D = 0 * D :=
      congrArg (· * (D : Rat)) hsum
    rw [Rat.add_mul, Rat.add_mul, r_div_mul_cancel_r hD_ne, r_div_mul_cancel_r hD_ne,
        r_div_mul_cancel_r hD_ne, Rat.zero_mul] at h1
    rw [← Rat.intCast_add, ← Rat.intCast_add, ← Rat.intCast_zero] at h1
    exact Rat.intCast_inj.mp h1
  rw [ha_eq, hb_eq, hL_eq, hv1_eq, hv2_eq, hv3_eq]
  rw [phi_div_eq_phiScaled aN bN LN v1N D haN_pos hLN_pos hDI_pos]
  rw [phi_div_eq_phiScaled aN bN LN v2N D haN_pos hLN_pos hDI_pos]
  rw [phi_div_eq_phiScaled aN bN LN v3N D haN_pos hLN_pos hDI_pos]
  have hscaled := phiScaled_sum_nonneg aN bN LN v1N v2N v3N haN_pos haNbN hLN_pos hsumN
  have hden_pos : (0 : Rat) < (((aN * LN : Int) : Rat)) :=
    Rat.intCast_lt_intCast.mpr (Int.mul_pos haN_pos hLN_pos)
  rw [r_add_div, r_add_div]
  have hnum_nonneg : (0 : Rat) ≤
      ((phiScaled aN bN LN v1N + phiScaled aN bN LN v2N + phiScaled aN bN LN v3N : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr hscaled
  rw [Rat.intCast_add, Rat.intCast_add] at hnum_nonneg
  rw [Rat.div_def]
  exact Rat.mul_nonneg hnum_nonneg (r_inv_nonneg (Rat.le_of_lt hden_pos))

/-! ## Section 3: Exact rational integration and counterexample certificates (F_1, F_2, f_3)

We use a lightweight exact fraction type `Q = (num, den)` with `den > 0` so that every
exact rational integral reduces directly in the Lean kernel via `decide` (no `native_decide`,
no extra axioms), together with `toRat` connecting `Q` to `Rat`. -/

structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

def mk' (n d : Int) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def neg (p : Q) : Q := ⟨-p.num, p.den, p.den_pos⟩

def add (p q : Q) : Q :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def sub (p q : Q) : Q := add p (neg q)

def mul (p q : Q) : Q :=
  ⟨p.num * q.num, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def div (p q : Q) : Q :=
  if hq : 0 < q.num then
    ⟨p.num * q.den, p.den * q.num, Int.mul_pos p.den_pos hq⟩
  else if hq2 : q.num < 0 then
    ⟨-p.num * q.den, p.den * (-q.num), Int.mul_pos p.den_pos (by omega)⟩
  else
    ofInt 0

def leBool (p q : Q) : Bool := decide (p.num * q.den ≤ q.num * p.den)
def ltBool (p q : Q) : Bool := decide (p.num * q.den < q.num * p.den)
def eqBool (p q : Q) : Bool := decide (p.num * q.den = q.num * p.den)

def min (p q : Q) : Q := if leBool p q then p else q
def max (p q : Q) : Q := if leBool p q then q else p

def toRat (p : Q) : Rat := (p.num : Rat) / (p.den : Rat)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : Neg Q := ⟨neg⟩

def frac (n : Int) (d : Int) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

end Q

/-- Exact piecewise-linear trapezoidal integral matching `phi_int_frac` in `verify_exact.py`. -/
def pwlIntList (u1 u2 : Q) : List (Q × Q) → Q
  | (t0, y0) :: (t1, y1) :: rest =>
    let x0 := Q.max u1 t0
    let x1 := Q.min u2 t1
    let seg :=
      if Q.leBool x1 x0 then Q.ofInt 0
      else
        let f0 := y0 + (y1 - y0) * (x0 - t0) / (t1 - t0)
        let f1 := y0 + (y1 - y0) * (x1 - t0) / (t1 - t0)
        (f0 + f1) * (x1 - x0) / Q.ofInt 2
    seg + pwlIntList u1 u2 ((t1, y1) :: rest)
  | _ => Q.ofInt 0

/-- Exact rational integral of `Phi_{a,b,L}(v)` over `[u1, u2]`. -/
def phiInt (u1 u2 a b L : Q) : Q :=
  if Q.leBool u2 u1 then Q.ofInt 0
  else
    let lo := Q.min u1 (Q.ofInt (-2) * b - L - Q.ofInt 1)
    let hi := Q.max u2 (b + L + Q.ofInt 1)
    pwlIntList u1 u2 [
      (lo, Q.ofInt (-1)),
      (Q.ofInt (-2) * b - L, Q.ofInt (-1)),
      (Q.ofInt (-2) * b, Q.ofInt 2),
      (Q.ofInt (-2) * a, Q.ofInt 2),
      (a, Q.ofInt (-1)),
      (b, Q.ofInt (-1)),
      (b + L, Q.ofInt 2),
      (hi, Q.ofInt 2)
    ]

/-- Exact rational expectation `E[Phi_{a,b,L}(X - mu)]` for `F = (1 - p) U([0, 1]) + p U([s, t])`. -/
def E_phi_unifBox (p s t a b L : Q) : Q :=
  let mu := (Q.ofInt 1 - p) * Q.frac 1 2 + p * (s + t) / Q.ofInt 2
  let I_unif := phiInt (-mu) (Q.ofInt 1 - mu) a b L
  let I_box := phiInt (s - mu) (t - mu) a b L / (t - s)
  (Q.ofInt 1 - p) * I_unif + p * I_box

/-- Exact rational integral of `(a0 + m0 * (x - x0)) * (b0 + k0 * (x - x0))` over `[x0, x1]`. -/
def linProdInt (x0 x1 a0 m0 b0 k0 : Q) : Q :=
  let w := x1 - x0
  w * (a0 * b0 + (a0 * k0 + b0 * m0) * w / Q.ofInt 2 + m0 * k0 * w * w / Q.ofInt 3)

theorem Q_eq_toRat {p q : Q} (h : Q.eqBool p q = true) : p.toRat = q.toRat := by
  have heq : p.num * q.den = q.num * p.den := of_decide_eq_true h
  have hp_ne : (p.den : Rat) ≠ 0 := r_intCast_ne_zero (by have := p.den_pos; omega)
  have hq_ne : (q.den : Rat) ≠ 0 := r_intCast_ne_zero (by have := q.den_pos; omega)
  unfold Q.toRat
  apply r_mul_right_inj (mul_ne hq_ne hp_ne)
  rw [Rat.mul_comm (q.den : Rat) (p.den : Rat), ← Rat.mul_assoc, r_div_mul_cancel_r hp_ne]
  rw [Rat.mul_comm (p.den : Rat) (q.den : Rat), ← Rat.mul_assoc, r_div_mul_cancel_r hq_ne]
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, heq]
where
  mul_ne {x y : Rat} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
    intro h
    have := congrArg (· * y⁻¹) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel y hy, Rat.mul_one, Rat.zero_mul] at this
    exact hx this

theorem Q_lt_zero_toRat {p : Q} (h : Q.ltBool p (Q.ofInt 0) = true) : p.toRat < 0 := by
  have hlt : p.num * 1 < 0 * p.den := of_decide_eq_true h
  have hnum : p.num < 0 := by omega
  have hden_pos : (0 : Rat) < (p.den : Rat) := Rat.intCast_lt_intCast.mpr p.den_pos
  have hnum_neg : (p.num : Rat) < 0 := Rat.intCast_lt_intCast.mpr hnum
  unfold Q.toRat
  rw [Rat.div_def]
  have hinv_pos : (0 : Rat) < (p.den : Rat)⁻¹ := Rat.inv_pos.mpr hden_pos
  have := Rat.mul_lt_mul_of_pos_right hnum_neg hinv_pos
  rwa [Rat.zero_mul] at this

/-! ### Counterexample 1: F_1 = (1/2) U([0, 1]) + (1/2) U([13/20, 3/4]), mu = 3/5 -/

def F1_mu : Q := (Q.ofInt 1 - Q.frac 1 2) * Q.frac 1 2 + Q.frac 1 2 * (Q.frac 13 20 + Q.frac 3 4) / Q.ofInt 2

theorem F1_mean : F1_mu.toRat = (3 : Rat) / 5 :=
  Q_eq_toRat (q := Q.frac 3 5) (by decide)

theorem F1_mean_in_range :
    Q.leBool (Q.frac 1 3) (Q.frac 3 5) = true ∧ Q.leBool (Q.frac 3 5) (Q.frac 2 3) = true := by
  decide

def F1_val_7_13_30 : Q :=
  E_phi_unifBox (Q.frac 1 2) (Q.frac 13 20) (Q.frac 3 4) (Q.frac 7 100) (Q.frac 13 100) (Q.frac 3 10)

theorem F1_E_phi_7_13_30_eq : F1_val_7_13_30.toRat = (-6467 : Rat) / 28000 :=
  Q_eq_toRat (q := Q.frac (-6467) 28000) (by decide)

theorem F1_E_phi_7_13_30_neg : F1_val_7_13_30.toRat < 0 :=
  Q_lt_zero_toRat (by decide)

def F1_val_5_15_30 : Q :=
  E_phi_unifBox (Q.frac 1 2) (Q.frac 13 20) (Q.frac 3 4) (Q.frac 1 20) (Q.frac 3 20) (Q.frac 3 10)

theorem F1_E_phi_5_15_30_eq : F1_val_5_15_30.toRat = (-33 : Rat) / 160 :=
  Q_eq_toRat (q := Q.frac (-33) 160) (by decide)

theorem F1_E_phi_5_15_30_neg : F1_val_5_15_30.toRat < 0 :=
  Q_lt_zero_toRat (by decide)

/-! ### Counterexample 2: F_2 = (3/5) U([0, 1]) + (2/5) U([13/20, 3/4]), mu = 29/50 -/

def F2_mu : Q := (Q.ofInt 1 - Q.frac 2 5) * Q.frac 1 2 + Q.frac 2 5 * (Q.frac 13 20 + Q.frac 3 4) / Q.ofInt 2

theorem F2_mean : F2_mu.toRat = (29 : Rat) / 50 :=
  Q_eq_toRat (q := Q.frac 29 50) (by decide)

def F2_val : Q :=
  E_phi_unifBox (Q.frac 2 5) (Q.frac 13 20) (Q.frac 3 4) (Q.frac 9 100) (Q.frac 3 25) (Q.frac 3 10)

theorem F2_E_phi_eq : F2_val.toRat = (-451 : Rat) / 9000 :=
  Q_eq_toRat (q := Q.frac (-451) 9000) (by decide)

theorem F2_E_phi_neg : F2_val.toRat < 0 :=
  Q_lt_zero_toRat (by decide)

/-! ### Counterexample 3: f_3(x) = 1/2 + (1/2) tri(x; m = 7/10, h = 1/10), mu = 3/5 -/

def f3_mu : Q := (Q.ofInt 1 - Q.frac 1 2) * Q.frac 1 2 + Q.frac 1 2 * Q.frac 7 10

theorem f3_mean : f3_mu.toRat = (3 : Rat) / 5 :=
  Q_eq_toRat (q := Q.frac 3 5) (by decide)

/-- Verify `phi (1/10) (1/10) (3/10) v = -10 * v` for all `0 <= v < 1/10` (used on left half of `tri`). -/
theorem f3_phi_left_eq : ∀ v : Rat, 0 ≤ v → v < (1 : Rat) / 10 →
    phi ((1 : Rat) / 10) ((1 : Rat) / 10) ((3 : Rat) / 10) v = -10 * v := by
  intro v hl hr
  have h10_pos : (0 : Rat) < 10 := by
    have h1 : (0 : Rat) = ((0 : Int) : Rat) := rfl
    have h2 : (10 : Rat) = ((10 : Int) : Rat) := rfl
    rw [h1, h2]; exact Rat.intCast_lt_intCast.mpr (by decide : (0 : Int) < 10)
  have h10_inv_pos : (0 : Rat) < (10 : Rat)⁻¹ := Rat.inv_pos.mpr h10_pos
  have hneg1 : -2 * ((1 : Rat) / 10) - (3 : Rat) / 10 < 0 := by
    have hc : -2 * ((1 : Rat) / 10) - (3 : Rat) / 10 = ((-5 : Int) : Rat) / 10 := by
      rw [r_mul_div_assoc, r_sub_div]
      have : (-2 : Rat) * 1 - 3 = ((-5 : Int) : Rat) := by
        have h1 : (-2 : Rat) = ((-2 : Int) : Rat) := rfl
        have h2 : (1 : Rat) = ((1 : Int) : Rat) := rfl
        have h3 : (3 : Rat) = ((3 : Int) : Rat) := rfl
        rw [h1, h2, h3, ← Rat.intCast_mul, ← Rat.intCast_sub]; rfl
      rw [this]
    rw [hc, Rat.div_def]
    have hlt : ((-5 : Int) : Rat) < 0 := by
      have h0 : (0 : Rat) = ((0 : Int) : Rat) := rfl
      rw [h0]; exact Rat.intCast_lt_intCast.mpr (by decide : (-5 : Int) < 0)
    have := Rat.mul_lt_mul_of_pos_right hlt h10_inv_pos
    rwa [Rat.zero_mul] at this
  have hneg2 : -2 * ((1 : Rat) / 10) < 0 := by
    have hc : -2 * ((1 : Rat) / 10) = ((-2 : Int) : Rat) / 10 := by
      rw [r_mul_div_assoc, Rat.mul_one]; rfl
    rw [hc, Rat.div_def]
    have hlt : ((-2 : Int) : Rat) < 0 := by
      have h0 : (0 : Rat) = ((0 : Int) : Rat) := rfl
      rw [h0]; exact Rat.intCast_lt_intCast.mpr (by decide : (-2 : Int) < 0)
    have := Rat.mul_lt_mul_of_pos_right hlt h10_inv_pos
    rwa [Rat.zero_mul] at this
  have h1 : ¬ v ≤ -2 * ((1 : Rat) / 10) - (3 : Rat) / 10 := fun h =>
    r_not_le_of_lt hneg1 (Rat.le_trans hl h)
  have h2 : ¬ v < -2 * ((1 : Rat) / 10) := fun h =>
    r_not_le_of_lt (r_lt_trans h hneg2) hl
  have h3 : ¬ v ≤ -2 * ((1 : Rat) / 10) := fun h =>
    r_not_le_of_lt hneg2 (Rat.le_trans hl h)
  unfold phi
  simp [h1, h2, h3, hr]
  rw [Rat.div_def, r_inv_div, Rat.div_def]
  have hinv1 : (1 : Rat)⁻¹ = 1 := by
    have := r_div_self (by
      have : (1 : Rat) = ((1 : Int) : Rat) := rfl
      rw [this]; exact r_intCast_ne_zero (by omega) : (1 : Rat) ≠ 0)
    rwa [Rat.div_def, Rat.one_mul] at this
  rw [hinv1, Rat.mul_one, Rat.mul_comm, Rat.mul_neg, Rat.neg_mul]

def E_phi_f3_unif : Q := phiInt (Q.frac (-3) 5) (Q.frac 2 5) (Q.frac 1 10) (Q.frac 1 10) (Q.frac 3 10)

def E_phi_f3_tri_left : Q :=
  linProdInt (Q.ofInt 0) (Q.frac 1 10) (Q.ofInt 0) (Q.ofInt (-10)) (Q.ofInt 0) (Q.ofInt 100)

def E_phi_f3_tri_right : Q :=
  linProdInt (Q.frac 1 10) (Q.frac 2 10) (Q.ofInt (-1)) (Q.ofInt 10) (Q.ofInt 10) (Q.ofInt (-100))

def E_phi_f3 : Q :=
  Q.frac 1 2 * E_phi_f3_unif + Q.frac 1 2 * (E_phi_f3_tri_left + E_phi_f3_tri_right)

theorem f3_E_unif_eq : E_phi_f3_unif.toRat = (7 : Rat) / 20 :=
  Q_eq_toRat (q := Q.frac 7 20) (by decide)

theorem f3_E_tri_left_eq : E_phi_f3_tri_left.toRat = (-1 : Rat) / 3 :=
  Q_eq_toRat (q := Q.frac (-1) 3) (by decide)

theorem f3_E_tri_right_eq : E_phi_f3_tri_right.toRat = (-1 : Rat) / 3 :=
  Q_eq_toRat (q := Q.frac (-1) 3) (by decide)

theorem f3_E_tri_eq : (E_phi_f3_tri_left + E_phi_f3_tri_right).toRat = (-2 : Rat) / 3 :=
  Q_eq_toRat (q := Q.frac (-2) 3) (by decide)

theorem f3_E_phi_eq : E_phi_f3.toRat = (-19 : Rat) / 120 :=
  Q_eq_toRat (q := Q.frac (-19) 120) (by decide)

theorem f3_E_phi_neg : E_phi_f3.toRat < 0 :=
  Q_lt_zero_toRat (by decide)

/-! ### Section 4: Additional verify_exact.py evaluations and step-witness checks -/

def extra_p3_8 : Q :=
  E_phi_unifBox (Q.frac 3 8) (Q.frac 13 20) (Q.frac 3 4) (Q.frac 1 10) (Q.frac 1 10) (Q.frac 3 10)

theorem extra_p3_8_eq : extra_p3_8.toRat = (1 : Rat) / 128 :=
  Q_eq_toRat (q := Q.frac 1 128) (by decide)

def extra_p2_5_narrow : Q :=
  E_phi_unifBox (Q.frac 2 5) (Q.frac 17 25) (Q.frac 18 25) (Q.frac 3 25) (Q.frac 3 25) (Q.frac 3 10)

theorem extra_p2_5_narrow_eq : extra_p2_5_narrow.toRat = (-149 : Rat) / 1500 :=
  Q_eq_toRat (q := Q.frac (-149) 1500) (by decide)

theorem extra_p2_5_narrow_neg : extra_p2_5_narrow.toRat < 0 :=
  Q_lt_zero_toRat (by decide)

/-- Step-witness check for F_1: A = [13/20, 3/4], B = [3/10, 1/2], disjoint, P(A) - P(B) = 9/20 > 1/3. -/
theorem F1_step_check :
    let PA := Q.frac 1 2 + Q.frac 1 2 * (Q.frac 3 4 - Q.frac 13 20)
    let PB := Q.frac 1 2 * (Q.frac 1 2 - Q.frac 3 10)
    Q.leBool (Q.frac 1 2) (Q.frac 13 20) = true ∧
    Q.eqBool (PA - PB) (Q.frac 9 20) = true ∧
    Q.ltBool (Q.frac 1 3) (PA - PB) = true := by decide

/-- Step-witness check for F_2: A = [13/20, 3/4], B = [6/25, 11/25], disjoint, P(A) - P(B) = 17/50 > 1/3. -/
theorem F2_step_check :
    let PA := Q.frac 2 5 + Q.frac 3 5 * (Q.frac 3 4 - Q.frac 13 20)
    let PB := Q.frac 3 5 * (Q.frac 11 25 - Q.frac 6 25)
    Q.leBool (Q.frac 11 25) (Q.frac 13 20) = true ∧
    Q.eqBool (PA - PB) (Q.frac 17 50) = true ∧
    Q.ltBool (Q.frac 1 3) (PA - PB) = true := by decide

end PuccettiWangCM
