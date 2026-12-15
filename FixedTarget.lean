import Spec

open scoped BigOperators

namespace LevSpec
universe u
variable (G : Type u) [Fintype G] [AddCommGroup G]

/-- The index of the full, nonempty prefix. -/
def finalIndex : Fin (Fintype.card G) :=
  ⟨Fintype.card G - 1, by have := Fintype.card_pos (α := G); omega⟩

theorem last_prefix_eq_total (π : Ordering G) :
    prefixSum G π (finalIndex G) = ∑ x : G, x := by
  classical
  unfold prefixSum
  have hpos := Fintype.card_pos (α := G)
  have hlen : (finalIndex G).val + 1 = (List.ofFn fun i => π i).length := by
    simp only [finalIndex, List.length_ofFn]
    omega
  rw [hlen, List.take_length, List.sum_ofFn]
  exact Equiv.sum_comp π id

theorem total_mem_range (π : Ordering G) : (∑ x : G, x) ∈ range G π := by
  rw [mem_range_iff]
  exact ⟨finalIndex G, last_prefix_eq_total G π⟩

/-- Miss probability for the deterministic target equal to the total group sum. -/
noncomputable def totalMissProbability : ℝ := by
  classical
  letI := orderingFintype G
  exact 𝔼 π : Ordering G, (if ((∑ x : G, x) ∈ range G π) then (0 : ℝ) else 1)

theorem total_miss_probability_zero : totalMissProbability G = 0 := by
  classical
  simp [totalMissProbability, total_mem_range]

#print axioms last_prefix_eq_total
#print axioms total_mem_range
#print axioms total_miss_probability_zero
end LevSpec
