import Cutoff
import Collision

open Filter
open scoped Topology
namespace LevSqueeze

/-- Arithmetic step only, after deriving the good/bad collision bounds from the actual model. -/
theorem moment_from_error_bound {ι : Type*} {l : Filter ι}
    (n : ι → ℕ) (hn : Tendsto n l atTop) (k d : ℕ) (mu : ι → ℝ)
    (C : ℝ) (h :
      ∀ᶠ i in l, |mu i - ((n i).choose k : ℝ)/(n i : ℝ)^k| ≤
        (n i : ℝ)^d * (6/7 : ℝ)^((n i).sqrt) + C * ((n i).sqrt : ℝ)/(n i : ℝ)) :
    Tendsto mu l (𝓝 (1/(k.factorial : ℝ))) := by
  have he1 := (LevCutoff.polynomial_geometric_vanishes d
    (show 0 ≤ (6/7 : ℝ) by norm_num) (show (6/7 : ℝ) < 1 by norm_num)).comp hn
  have he2 := (LevCutoff.sqrt_is_sublinear.comp hn).const_mul C
  have he : Tendsto (fun i => (n i : ℝ)^d * (6/7 : ℝ)^((n i).sqrt) +
      C * ((n i).sqrt : ℝ)/(n i : ℝ)) l (𝓝 0) := by
    simpa [Function.comp_def, mul_div_assoc] using he1.add he2
  let b : ι → ℝ := fun i => ((n i).choose k : ℝ)/(n i : ℝ)^k
  have hb : Tendsto b l (𝓝 (1/(k.factorial : ℝ))) := (LevLimit.reference_limit k).comp hn
  have hlow := hb.sub he
  have hhigh := hb.add he
  simp only [sub_zero] at hlow
  simp only [add_zero] at hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [h] with i hi
    have := (abs_le.mp hi).1
    dsimp [b]
    linarith
  · filter_upwards [h] with i hi
    have := (abs_le.mp hi).2
    dsimp [b]
    linarith

#print axioms moment_from_error_bound
end LevSqueeze
