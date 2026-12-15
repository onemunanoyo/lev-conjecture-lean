import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

open Filter
open scoped Topology
namespace LevCutoff

theorem sqrt_goes_to_infinity : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun m => (eventually_ge_atTop (m*m)).mono fun _ h =>
    Nat.le_sqrt.2 h

theorem sqrt_is_sublinear :
    Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => (1 : ℝ) / Nat.sqrt n) atTop (𝓝 0) :=
    (tendsto_const_div_pow 1 1 (by decide)).comp sqrt_goes_to_infinity |>.congr
      (fun n => by simp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [sqrt_goes_to_infinity.eventually (eventually_ge_atTop 1)] with n hn
    have hm : 0 < (Nat.sqrt n : ℝ) := by exact_mod_cast (show 0 < n.sqrt by omega)
    have hs : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sqrt_le n
    have hp : 0 < (n : ℝ) := by nlinarith
    exact (div_le_div_iff₀ hp hm).2 (by simpa using hs)

theorem sqrt_budget : ∀ᶠ n : ℕ in atTop, 16 * Nat.sqrt n ≤ n := by
  filter_upwards [sqrt_goes_to_infinity.eventually (eventually_ge_atTop 16)] with n hn
  exact (Nat.mul_le_mul_right _ hn).trans (Nat.sqrt_le n)

theorem polynomial_geometric_vanishes (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * r^(Nat.sqrt n)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (2*k) hr h1).comp sqrt_goes_to_infinity
  have hu : Tendsto (fun n : ℕ => (4 : ℝ)^k * ((Nat.sqrt n : ℝ)^(2*k) * r^(Nat.sqrt n)))
      atTop (𝓝 0) := by simpa [Function.comp_def] using h.const_mul ((4 : ℝ)^k)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [sqrt_goes_to_infinity.eventually (eventually_ge_atTop 1)] with n hn
    have hnr : (1 : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hn
    have hs : (n : ℝ) ≤ ((Nat.sqrt n : ℝ)+1)^2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' n).le
    have hpow : (n : ℝ)^k ≤ ((4 : ℝ) * (Nat.sqrt n : ℝ)^2)^k :=
      pow_le_pow_left₀ (by positivity) (hs.trans (by nlinarith)) _
    calc
      (n : ℝ)^k * r^(Nat.sqrt n) ≤ ((4 : ℝ) * (Nat.sqrt n : ℝ)^2)^k * r^(Nat.sqrt n) :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg hr _)
      _ = (4 : ℝ)^k * ((Nat.sqrt n : ℝ)^(2*k) * r^(Nat.sqrt n)) := by
        rw [mul_pow, ← pow_mul, mul_assoc]

#print axioms sqrt_is_sublinear
#print axioms sqrt_budget
#print axioms polynomial_geometric_vanishes
end LevCutoff
