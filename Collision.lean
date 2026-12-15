import Limit
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
namespace LevLimit
noncomputable section
open Finset
open scoped Classical
variable {Ω T G : Type*} [Fintype Ω] [Fintype G] [Fintype T]

omit [Fintype Ω] [Fintype G] in
theorem visits_count (f : Ω → T → G) (a : Ω) (y : G) (k : ℕ) :
    (((visits f (a,y)).choose k) : ℝ) =
      ∑ S ∈ powersetCard k (univ : Finset T), if ∀ t ∈ S, f a t = y then (1 : ℝ) else 0 := by
  rw [sum_boole]
  unfold visits
  rw [← card_powersetCard]
  congr 2
  ext S
  simp [Finset.subset_iff, and_comm]

theorem one_target (g : T → G) (S : Finset T) (hS : S.Nonempty) :
    (∑ y : G, if ∀ t ∈ S, g t = y then (1 : ℝ) else 0) =
      if ∃ y, ∀ t ∈ S, g t = y then (1 : ℝ) else 0 := by
  obtain ⟨t,ht⟩ := hS
  by_cases h : ∃ y, ∀ u ∈ S, g u = y
  · rw [if_pos h]
    obtain ⟨y,hy⟩ := h
    rw [sum_eq_single_of_mem y (mem_univ y), if_pos hy]
    intro z _ hne
    exact if_neg fun hz => hne ((hz t ht).symm.trans (hy t ht))
  · rw [if_neg h]
    exact sum_eq_zero fun y _ => if_neg fun hy => h ⟨y,hy⟩

def collisions (f : Ω → T → G) (S : Finset T) : ℕ :=
  (univ.filter fun a => ∃ y, ∀ t ∈ S, f a t = y).card

theorem collision_formula (f : Ω → T → G) {k : ℕ} (hk : 0 < k) :
    uniformMoment f k = (∑ S ∈ powersetCard k (univ : Finset T), (collisions f S : ℝ)) /
        (Fintype.card Ω : ℝ) / (Fintype.card G : ℝ) := by
  unfold uniformMoment moment jointWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, visits_count]
  have move (a : Ω) :
      (∑ y : G, ∑ S ∈ powersetCard k (univ : Finset T),
          if ∀ t ∈ S, f a t = y then (1 : ℝ) else 0) =
        ∑ S ∈ powersetCard k (univ : Finset T), if ∃ y, ∀ t ∈ S, f a t = y then (1 : ℝ) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun S hS => one_target (f a) S (card_pos.mp ?_)
    rwa [(mem_powersetCard.mp hS).2]
  simp_rw [move]
  rw [sum_comm]
  simp only [sum_boole, collisions, div_eq_mul_inv, mul_inv]
  ring

theorem moment_zero (f : Ω → T → G) [Nonempty Ω] [Nonempty G] :
    uniformMoment f 0 = 1 := by
  simp only [uniformMoment, moment, jointWeight, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Finset.sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem moment_one (f : Ω → T → G) [Nonempty Ω] [Nonempty G]
    (h : Fintype.card T = Fintype.card G) : uniformMoment f 1 = 1 := by
  have hc (S : Finset T) (hS : S ∈ powersetCard 1 (univ : Finset T)) :
      collisions f S = Fintype.card Ω := by
    obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp hS).2
    simp [collisions]
  rw [collision_formula f Nat.one_pos, sum_congr rfl (fun S hS => congrArg Nat.cast (hc S hS)),
    sum_const, card_powersetCard, card_univ, h, Nat.choose_one_right, nsmul_eq_mul,
    mul_div_cancel_right₀ _ (by positivity), div_self (by positivity)]

open Filter Topology

theorem falling_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Tendsto (fun n : ℕ => ((n-k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      rw [← tendsto_add_atTop_iff_nat k]
      simpa using tendsto_natCast_div_add_atTop (k : ℝ)
    simpa only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', div_mul_div_comm, one_mul]
      using h.mul ih

theorem reference_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ)^k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  refine ((falling_limit k).div_const (k.factorial : ℝ)).congr fun n => ?_
  dsimp
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_right_comm,
    mul_div_cancel_left₀ _ (by positivity)]

/-- Relative error of the collision probability for one set of time indices. -/
def relative (f : Ω → T → G) (k : ℕ) (S : Finset T) : ℝ :=
  (Fintype.card G : ℝ)^k *
    ((collisions f S : ℝ) / (Fintype.card Ω : ℝ) / (Fintype.card G : ℝ)) - 1

theorem error_identity (f : Ω → T → G) [Nonempty G] {k : ℕ} (hk : 0 < k) :
    uniformMoment f k - ((Fintype.card T).choose k : ℝ) / (Fintype.card G : ℝ)^k =
      (∑ S ∈ powersetCard k (univ : Finset T), relative f k S) / (Fintype.card G : ℝ)^k := by
  rw [collision_formula f hk]
  have sd (s : Finset (Finset T)) (v : Finset T → ℝ) (n : ℝ) :
      (∑ i ∈ s, v i / n) = (∑ i ∈ s, v i) / n := by simp only [div_eq_mul_inv, Finset.sum_mul]
  unfold relative
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sd, sd,
    sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_one,
    sub_div, mul_div_cancel_left₀ _ (by positivity)]

theorem good_bad_bound (f : Ω → T → G) [Nonempty G]
    (hT : Fintype.card T = Fintype.card G) {k : ℕ} (hk : 0 < k)
    (bad : Finset (Finset T)) {δ C : ℝ} (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (good : ∀ S : Finset T, S.card = k → S ∉ bad → |relative f k S| ≤ δ)
    (rough : ∀ S : Finset T, S.card = k → S ∈ bad → |relative f k S| ≤ C) :
    |uniformMoment f k - ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ)^k| ≤
      δ + (bad.card : ℝ) / (Fintype.card G : ℝ)^k * C := by
  have he := error_identity f hk
  rw [hT] at he
  rw [he, abs_div, abs_of_pos (show 0 < (Fintype.card G : ℝ)^k by positivity)]
  let D := powersetCard k (univ : Finset T)
  have hsum : |∑ S ∈ D, relative f k S| ≤ ∑ S ∈ D, (δ + (if S ∈ bad then (1:ℝ) else 0) * C) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
    have hs := (mem_powersetCard.mp hS).2
    by_cases hb : S ∈ bad
    · simp only [hb, if_true, one_mul]
      exact (rough S hs hb).trans (le_add_of_nonneg_left hd)
    · simpa [hb] using good S hs hb
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole, filter_mem_eq_inter] at hsum
  have hD : (D.card : ℝ) ≤ (Fintype.card G : ℝ)^k := by
    unfold D
    rw [card_powersetCard, card_univ, hT]
    exact_mod_cast Nat.choose_le_pow (Fintype.card G) k
  have hI : ((D ∩ bad).card : ℝ) ≤ (bad.card : ℝ) :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hp : 0 < (Fintype.card G : ℝ)^k := by positivity
  refine (div_le_div_of_nonneg_right (hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hD hd)
    (mul_le_mul_of_nonneg_right hI hc))) hp.le).trans ?_
  rw [add_div, mul_div_cancel_left₀ _ hp.ne', div_mul_eq_mul_div]

#print axioms good_bad_bound
#print axioms collision_formula
#print axioms moment_zero
#print axioms moment_one
#print axioms reference_limit
#print axioms error_identity
end
end LevLimit
