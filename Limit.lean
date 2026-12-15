import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators

open Filter Topology Finset
noncomputable section
namespace LevLimit

/-- Pascal cancellation, valid at every truncation order. -/
theorem pascal (m K : ℕ) :
    ∑ k ∈ range (K+1), (-1 : ℝ)^k * ((m+1).choose k : ℝ) =
      (-1 : ℝ)^K * (m.choose K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem remainder (m K : ℕ) :
    |(∑ k ∈ range (K+1), (-1 : ℝ)^k * (m.choose k : ℝ)) -
      (if m = 0 then 1 else 0 : ℝ)| ≤ (m.choose (K+1) : ℝ) := by
  cases m with
  | zero =>
    have h : ∀ j : ℕ, (∑ k ∈ range (j+1), (-1 : ℝ)^k * (Nat.choose 0 k : ℝ)) = 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [sum_range_succ, ih]; simp
    simp [h]
  | succ m =>
    rw [pascal, if_neg (Nat.succ_ne_zero m), sub_zero, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, Nat.choose_succ_succ, Nat.cast_add,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- A finite nonnegative measure; no normalization needed. -/
def moment {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (W : Ω → ℕ) (k : ℕ) :=
  ∑ x, w x * ((W x).choose k : ℝ)

def absence {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (W : Ω → ℕ) :=
  ∑ x, w x * (if W x = 0 then 1 else 0 : ℝ)

theorem integrated {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (W : Ω → ℕ)
    (hw : ∀ x, 0 ≤ w x) (K : ℕ) :
    |(∑ k ∈ range (K+1), (-1 : ℝ)^k * moment w W k) - absence w W| ≤
      moment w W (K+1) := by
  unfold moment absence
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  simp only [mul_left_comm ((-1 : ℝ)^_) (w x), ← Finset.mul_sum, ← mul_sub,
    abs_mul, abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_left (remainder (W x) K) (hw x)

/-- Explicit finite error budget for an absence probability, given a
Bonferroni inequality at a single truncation order. -/
theorem budget (M : ℕ → ℝ) (p : ℝ) (K : ℕ)
    (hB : |(∑ k ∈ range (K+1), (-1 : ℝ)^k * M k) - p| ≤ M (K+1)) :
    |(1 - p) - (1 - Real.exp (-1))| ≤
      ((K+1).succ : ℝ) / (((K+1).factorial : ℝ) * ((K+1 : ℕ) : ℝ)) +
      (∑ k ∈ range (K+1), |M k - 1 / (k.factorial : ℝ)|) + M (K+1) := by
  let A := ∑ k ∈ range (K+1), (-1 : ℝ)^k / k.factorial
  let B := ∑ k ∈ range (K+1), (-1 : ℝ)^k * M k
  have hA : |Real.exp (-1) - A| ≤
      ((K+1).succ : ℝ) / (((K+1).factorial : ℝ) * ((K+1 : ℕ) : ℝ)) := by
    simpa [A] using Real.exp_bound (x := -1) (by simp) (Nat.succ_pos K)
  have hAB : |A - B| ≤ ∑ k ∈ range (K+1), |M k - 1 / (k.factorial : ℝ)| := by
    unfold A B
    rw [abs_sub_comm, ← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_one_div, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [show (1 - p) - (1 - Real.exp (-1)) =
    (Real.exp (-1) - A + (A - B)) + (B - p) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hAB)) hB)

theorem limit {ι : Type*} {l : Filter ι} (M : ι → ℕ → ℝ) (p : ι → ℝ)
    (hM : ∀ k : ℕ, Tendsto (fun i => M i k) l (𝓝 (1 / (k.factorial : ℝ))))
    (hB : ∀ K : ℕ, ∀ i, |(∑ k ∈ range (K+1), (-1 : ℝ)^k * M i k) - p i| ≤ M i (K+1)) :
    Tendsto p l (𝓝 (Real.exp (-1))) := by
  let S := fun j : ℕ => ∑ k ∈ range j, (-1 : ℝ)^k / (k.factorial : ℝ)
  let R := fun j : ℕ => 1 / (j.factorial : ℝ)
  have hs : Tendsto S atTop (𝓝 (Real.exp (-1))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)).tendsto_sum_nat
  have hr : Tendsto R atTop (𝓝 0) := by
    simpa [R] using (NormedSpace.expSeries_div_summable (1 : ℝ)).tendsto_atTop_zero
  have ht (j : ℕ) :
      Tendsto (fun i => ∑ k ∈ range j, (-1 : ℝ)^k * M i k) l (𝓝 (S j)) := by
    unfold S
    refine tendsto_finset_sum _ fun k _ => ?_
    simpa only [mul_one_div] using (hM k).const_mul ((-1 : ℝ)^k)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj, h⟩ := ((eventually_ge_atTop 1).and
      ((hs.sub hr).eventually (lt_mem_nhds (show a < Real.exp (-1) - 0 by simpa using ha)))).exists
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    filter_upwards [((ht (K+1)).sub (hM (K+1))).eventually (lt_mem_nhds h)] with i hi
    exact lt_of_lt_of_le hi (by linarith [(abs_le.mp (hB K i)).2])
  · intro b hb
    obtain ⟨j, hj, h⟩ := ((eventually_ge_atTop 1).and
      ((hs.add hr).eventually (gt_mem_nhds (show Real.exp (-1) + 0 < b by simpa using hb)))).exists
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    filter_upwards [((ht (K+1)).add (hM (K+1))).eventually (gt_mem_nhds h)] with i hi
    exact lt_of_le_of_lt (by linarith [(abs_le.mp (hB K i)).1]) hi

/-- Conditional reduction only: the fixed-order binomial moment estimates remain external. -/
theorem coverage {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (W : ∀ i, Ω i → ℕ) (hw : ∀ i x, 0 ≤ w i x)
    (hM : ∀ k : ℕ, Tendsto (fun i => moment (w i) (W i) k) l (𝓝 (1 / (k.factorial : ℝ)))) :
    Tendsto (fun i => 1 - absence (w i) (W i)) l (𝓝 (1 - Real.exp (-1))) :=
  tendsto_const_nhds.sub (limit (fun i => moment (w i) (W i))
    (fun i => absence (w i) (W i)) hM (fun K i => integrated _ _ (hw i) K))


section Maps
variable {Ω T G : Type*} [Fintype Ω] [Fintype G] [Fintype T]

def jointWeight (_x : Ω × G) : ℝ :=
  ((Fintype.card Ω : ℝ) * (Fintype.card G : ℝ))⁻¹

def visits (f : Ω → T → G) (x : Ω × G) : ℕ := by
  classical
  exact (univ.filter fun t => f x.1 t = x.2).card

def uniformMoment (f : Ω → T → G) (k : ℕ) : ℝ :=
  moment jointWeight (visits f) k

open scoped Classical in
theorem mean_identity [Nonempty Ω] [Nonempty G] (f : Ω → T → G) :
    (∑ a, ((univ.image (f a)).card : ℝ)) /
       (Fintype.card Ω : ℝ) / (Fintype.card G : ℝ) =
    1 - absence jointWeight (visits f) := by
  have local_sum (a : Ω) :
      (∑ y : G, (if visits f (a,y) = 0 then 1 else 0 : ℝ)) =
        (Fintype.card G : ℝ) - ((univ.image (f a)).card : ℝ) := by
    have ind (y : G) : (if visits f (a,y) = 0 then 1 else 0 : ℝ) =
        1 - (if y ∈ univ.image (f a) then 1 else 0 : ℝ) := by
      have hv : visits f (a,y) ≠ 0 ↔ y ∈ univ.image (f a) := by
        rw [← Nat.pos_iff_ne_zero]
        simp [visits, Finset.card_pos, Finset.Nonempty]
      by_cases h : visits f (a,y) = 0 <;> simp [← hv,h]
    simp_rw [ind]
    rw [sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter]
    simp
  unfold absence
  rw [Fintype.sum_prod_type]
  unfold jointWeight
  simp_rw [← Finset.mul_sum, local_sum]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have ho : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hg : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_sub, inv_mul_cancel₀ (mul_ne_zero ho hg), sub_sub_cancel, mul_inv]
  simp only [div_eq_mul_inv]
  ring
end Maps

/- An exact theorem for varying finite maps, conditional on fixed-order
binomial moments of the multiplicity of an independent uniform target. -/
open scoped Classical in
theorem mean_limit {ι : Type*} {l : Filter ι} {Ω T G : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Fintype (T i)] [∀ i, Fintype (G i)]
    [∀ i, Nonempty (Ω i)] [∀ i, Nonempty (G i)]
    (f : ∀ i, Ω i → T i → G i)
    (hM : ∀ k : ℕ, Tendsto (fun i => uniformMoment (f i) k) l (𝓝 (1 / (k.factorial : ℝ)))) :
    Tendsto (fun i => (∑ a, ((univ.image (f i a)).card : ℝ)) /
      (Fintype.card (Ω i) : ℝ) / (Fintype.card (G i) : ℝ)) l (𝓝 (1 - Real.exp (-1))) := by
  simp_rw [mean_identity]
  exact coverage (Ω := fun i => Ω i × G i) (fun _ => jointWeight) (fun i => visits (f i))
    (by intros; unfold jointWeight; positivity) hM

#print axioms mean_limit

#print axioms budget
#print axioms coverage
end LevLimit
