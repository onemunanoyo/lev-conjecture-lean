import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Exact target specification; this file does not claim the conjecture. -/
open Filter
open scoped Topology BigOperators

namespace LevSpec
universe u

abbrev Ordering (G : Type u) [Fintype G] := Fin (Fintype.card G) ≃ G

variable (G : Type u) [Fintype G]

/-- Each possible ordering is counted once. -/
noncomputable def orderingFintype : Fintype (Ordering G) :=
  Fintype.ofFinite (Ordering G)

section Group
variable [AddCommGroup G]

/-- Positive-prefixSum sum: index k=0 denotes the prefixSum of length 1. -/
def prefixSum (π : Ordering G) (k : Fin (Fintype.card G)) : G :=
  ((List.ofFn fun i => π i).take (k.val + 1)).sum

/-- The empty prefixSum is excluded; the full prefixSum is included. -/
noncomputable def range (π : Ordering G) : Finset G := by
  classical
  exact Finset.univ.image (prefixSum G π)

/-- Expectation under the uniform law on all orderings, divided by group order. -/
noncomputable def meanFraction : ℝ := by
  classical
  letI := orderingFintype G
  exact (∑ π : Ordering G, ((range G π).card : ℝ)) /
    (Fintype.card (Ordering G) : ℝ) / (Fintype.card G : ℝ)

noncomputable def hitProbability (visited : Ordering G → Finset G) : ℝ := by
  classical
  letI := orderingFintype G
  exact 𝔼 π : Ordering G, 𝔼 x : G, (if x ∈ visited π then (1 : ℝ) else 0)

theorem meanFraction_hitProbability : meanFraction G = hitProbability G (range G) := by
  classical
  letI := orderingFintype G
  have h (π : Ordering G) :
      (𝔼 x : G, (if x ∈ range G π then (1 : ℝ) else 0)) =
        ((range G π).card : ℝ) / (Fintype.card G : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  unfold meanFraction hitProbability
  simp_rw [h, Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [div_right_comm]

end Group

/-- Lev's asymptotic for arbitrary sequences of finite abelian groups with size
    tending to infinity. No hypothesis on exponents, torsion, or enumeration. -/
def Conjecture : Prop :=
  ∀ (A : ℕ → Type u) [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)],
    Tendsto (fun i => Fintype.card (A i)) atTop atTop →
    Tendsto (fun i => meanFraction (A i)) atTop (𝓝 (1 - Real.exp (-1)))

/-- Direct uniform epsilon form, with no restriction on how groups are chosen. -/
def UniformConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (A : Type u) [Fintype A] [AddCommGroup A],
    N ≤ Fintype.card A → |meanFraction A - (1 - Real.exp (-1))| < ε

noncomputable def permOfOrdering : Ordering G ≃ Equiv.Perm G :=
  Equiv.equivCongr (Fintype.equivFin G).symm (Equiv.refl G)

theorem ordering_card :
    @Fintype.card (Ordering G) (orderingFintype G) = (Fintype.card G).factorial := by
  classical
  letI := orderingFintype G
  calc
    Fintype.card (Ordering G) = Fintype.card (Equiv.Perm G) :=
      Fintype.card_congr (permOfOrdering G)
    _ = (Fintype.card G).factorial := Fintype.card_perm

section Sanity
variable [AddCommGroup G] {π : Ordering G}

theorem mem_range_iff (x : G) :
    x ∈ range G π ↔ ∃ k : Fin (Fintype.card G),
      ((List.ofFn fun i => π i).take (k.val+1)).sum = x := by
  classical
  simp [range, prefixSum]

theorem range_card_le : (range G π).card ≤ Fintype.card G :=
  Finset.card_le_univ _

noncomputable def interiorRange (π : Ordering G) : Finset G := by
  classical
  exact (Finset.univ.filter
    (fun k : Fin (Fintype.card G) => k.val+1 < Fintype.card G)).image (prefixSum G π)

theorem interior_subset : interiorRange G π ⊆ range G π := by
  classical
  intro x hx
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

theorem range_card_le_interior_add_one :
    (range G π).card ≤ (interiorRange G π).card + 1 := by
  classical
  have hp : 0 < Fintype.card G := Fintype.card_pos
  let last : Fin (Fintype.card G) := ⟨Fintype.card G - 1, by omega⟩
  have hsub : range G π ⊆ insert (prefixSum G π last) (interiorRange G π) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hk : k.val+1 < Fintype.card G
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [hk]))
    · have he : k = last := Fin.ext (by dsimp [last]; have := k.isLt; omega)
      rw [he]
      exact Finset.mem_insert_self _ _
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

end Sanity

#print axioms meanFraction_hitProbability
#print axioms ordering_card
#print axioms mem_range_iff
#print axioms range_card_le
#print axioms interior_subset
#print axioms range_card_le_interior_add_one
end LevSpec
