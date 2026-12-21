import ColdStartV13.VisitGaussianZeroMismatch
import ColdStartV13.VisitScheduledAccuracy

namespace ColdStartV13.VisitGaussianV0704Step39FiniteReturnRMS
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianInitialMismatch (rms mem_linear linear_error)
open MeasureTheory Finset
noncomputable section

theorem weight_nonneg (p : ℕ) (i : Clock p) : 0≤outputWeight p i :=
  (clenshawCurtis_bounds (gridN p) i).1.le

theorem weight_mass (p : ℕ) (hp : 1≤p) : (∑ i : Clock p,outputWeight p i)=1 := by
  change (∑ i : Clock p,clenshawCurtis (gridN p) i)=1
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [←order_gridN p hp,clenshawCurtis] using
    weight_mass_one (gridN p) ((order (gridN p):ℝ)^2-1)

/-- Square integrability propagates backwards along the real output
rank, not along creator depth. The bounds charge exactly the
literal next-output weights and one same-tape clock RMS error. -/
theorem backward {Ω E : Type} {V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (p : ℕ) (rank : V→ℕ) (out : V→Clock p→V)
    (ret extra : V→Ω→E) (e : ℝ)
    (hRank : ∀ v,0<rank v→∀i,rank (out v i)+1=rank v)
    (hTerm : ∀ v,rank v=0→MemLp (ret v) 2 μ)
    (hErr : ∀ v,0<rank v→MemLp (extra v) 2 μ ∧ rms μ (extra v)≤e)
    (hRead : ∀ v,0<rank v→∀w,
      ret v w=extra v w+∑ i,outputWeight p i • ret (out v i) w) :
    (∀ v,MemLp (ret v) 2 μ) ∧
      ∀ v,0<rank v→ rms μ (ret v)≤(∑ i,outputWeight p i*rms μ (ret (out v i)))+e := by
  have hh (k : ℕ) : ∀ v,rank v=k→MemLp (ret v) 2 μ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hz : k=0
      · exact hTerm v (hv.trans hz)
      · have hK : 0<rank v := hv.symm ▸ Nat.pos_of_ne_zero hz
        have hChild i : MemLp (ret (out v i)) 2 μ := by
          have hk := hRank v hK i
          exact ih _ (by omega) _ rfl
        exact mem_linear μ (outputWeight p) _ (extra v) (ret v)
          hChild (hErr v hK).1 (hRead v hK)
  have m v := hh (rank v) v rfl
  refine ⟨m,?_⟩
  intro v hv
  have h := linear_error μ (outputWeight p) (fun i=>ret (out v i)) (fun i=>m (out v i))
    (extra v) (ret v) (hErr v hv).1 (m v) (hRead v hv)
  have hAbs (i : Clock p) : |outputWeight p i|=outputWeight p i :=
    abs_of_nonneg (weight_nonneg p i)
  simp only [hAbs] at h
  exact h.trans (by linarith [(hErr v hv).2])

/-- Original output index is injective (distinct edge labels). Convert
the literal native clock sum to the child set required by the scalar
weighted-max theorem, without dropping a node or multiplying rows. -/
theorem finset_convert {V : Type*} [DecidableEq V] (p : ℕ) (out : Clock p→V)
    (ho : Function.Injective out) (e : V→ℝ) :
    let kids := Finset.univ.image out
    let ω := fun u=>if h : ∃i,out i=u then outputWeight p (Classical.choose h) else 0
    (∀ i,ω (out i)=outputWeight p i) ∧
      (∑ u∈kids,ω u*e u)=(∑ i,outputWeight p i*e (out i)) := by
  classical
  intro kids ω
  have he i : ω (out i)=outputWeight p i := by
    let h : ∃j,out j=out i := ⟨i,rfl⟩
    have ej : Classical.choose h=i := ho (Classical.choose_spec h)
    simp only [ω,dite_eq_left h,ej]
  refine ⟨he,?_⟩
  change ∑ u∈Finset.univ.image out,ω u*e u=_
  rw [sum_image]
  · exact Finset.sum_congr rfl (fun i _=>by rw [he i])
  · exact fun a _ b _ h=>ho h

end
end ColdStartV13.VisitGaussianV0704Step39FiniteReturnRMS
#print axioms ColdStartV13.VisitGaussianV0704Step39FiniteReturnRMS.weight_mass
#print axioms ColdStartV13.VisitGaussianV0704Step39FiniteReturnRMS.backward
#print axioms ColdStartV13.VisitGaussianV0704Step39FiniteReturnRMS.finset_convert
