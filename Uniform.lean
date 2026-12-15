import Spec

open Filter
open scoped Topology
namespace LevSpec
universe u

/-- No loss from expressing the limit through sequences of groups. -/
theorem uniform_of_conjecture (hc : Conjecture.{u}) : UniformConjecture.{u} := by
  classical
  intro ε he
  by_contra hn
  push_neg at hn
  choose A F D hsize herror using hn
  letI : ∀ i, Fintype (A i) := F
  letI : ∀ i, AddCommGroup (A i) := D
  have hlim : Tendsto (fun i => Fintype.card (A i)) atTop atTop :=
    tendsto_atTop_mono hsize tendsto_id
  have hev := (Metric.tendsto_nhds.mp (hc A hlim)) ε he
  obtain ⟨i,hi⟩ := hev.exists
  rw [Real.dist_eq] at hi
  exact not_lt.mpr (herror i) hi

theorem conjecture_of_uniform (hc : UniformConjecture.{u}) : Conjecture.{u} := by
  intro A _ _ h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := hc ε he
  filter_upwards [h.eventually (eventually_ge_atTop N)] with i hi
  rw [Real.dist_eq]
  exact hN (A i) hi

#print axioms uniform_of_conjecture
#print axioms conjecture_of_uniform
end LevSpec
