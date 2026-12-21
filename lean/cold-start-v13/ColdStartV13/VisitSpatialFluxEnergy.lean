import ColdStartV13.VisitSpatialJetEnergy
import ColdStartV13.VisitObservationBochnerClosure
namespace ColdStartV13.VisitSpatialFluxEnergy
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.VisitObservationBochner ColdStartV13.VisitObservationBochnerClosure
open ColdStartV13.GaussianObservation ColdStartV13.GaussianSobolev ColdStartV13.ObservationVelocity
open ColdStartV13.VisitSpatialJetEnergy ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature
open ColdStartV13.CurvatureBridge ColdStartV13.GainActualForwardClock
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

def entry (f:E→E) (X:E) (t:ℝ) (e:E) {n:ℕ} (I:Fin n→ι) (z:E) : ℝ :=
  inner ℝ e (iteratedFDeriv ℝ n f (X+t • z) (fun j=>basisDir (I j)))

private theorem entry_smooth {f:E→E} (hf:ContDiff ℝ ∞ f) (X:E) (t:ℝ) (e:E)
    {n:ℕ} (I:Fin n→ι) : ContDiff ℝ 2 (entry f X t e I) := by
  let A := (innerSL ℝ e).comp (ContinuousMultilinearMap.apply ℝ (fun _:Fin n=>E) E (fun i=>basisDir (I i)))
  have hy : ContDiff ℝ 2 (fun z:E=>X+t • z) := by fun_prop
  exact A.contDiff.comp ((hf.iteratedFDeriv_right (m:=2) (by simp)).comp hy)

private theorem entry_deriv {f:E→E} (hf:ContDiff ℝ ∞ f) (X:E) (t:ℝ) (e:E)
    {n:ℕ} (I:Fin n→ι) (i:ι) (z:E) :
    partialD i (entry f X t e I) z=t*(entry f X t e (Fin.cons i I) z) := by
  let y := X+t • z
  let w := fun m:Fin (n+1)=>basisDir (Fin.cons (α:=fun _:Fin (n+1)=>ι) i I m)
  let A := (innerSL ℝ e).comp (ContinuousMultilinearMap.apply ℝ (fun _:Fin n=>E) E (fun j=>basisDir (I j)))
  let T := t • ContinuousLinearMap.id ℝ E
  have hd := ((hf.iteratedFDeriv_right (i:=n) (m:=1) (by simp)).differentiable one_ne_zero y).hasFDerivAt
  have hy : HasFDerivAt (fun q:E=>X+t • q) T z := T.hasFDerivAt.const_add X
  have h : HasFDerivAt (entry f X t e I) _ z := A.hasFDerivAt.comp z (hd.comp z hy)
  unfold partialD;rw [h.fderiv]
  have h₁ : w 0 = basisDir i := rfl
  have h₂ : Fin.tail w = fun j=>basisDir (I j) := by funext j;simp [w,Fin.tail]
  change A ((fderiv ℝ (iteratedFDeriv ℝ n f) y) (t • basisDir i)) =
    t*(inner ℝ e ((iteratedFDeriv ℝ (n+1) f y) w))
  rw [map_smul,map_smul,iteratedFDeriv_succ_apply_left,h₁,h₂];rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem cons_sum_aux {α:Type} [Fintype α] {n:ℕ} (q:(Fin (n+1)→α) → ℝ) :
    (∑ t:Fin n→α, ∑ i:α,q (Fin.cons i t))=∑ t:Fin (n+1)→α,q t := by
  classical
  rw [Finset.sum_comm,←Fintype.sum_prod_type (fun p:α×(Fin n→α)=>q (Fin.cons p.1 p.2))]
  exact (Fin.consEquiv (fun _:Fin (n+1)=>α)).sum_comp q

/-- Dimension-free energy cost of one divergence of *any* frozen spatial
tensor order in the true moving observation. The remaining coordinate
word is summed before taking the cap, so it incurs no power of d. -/
theorem flux_word_price {μ:Measure E} [IsProbabilityMeasure μ] (X:E) {r g s:ℝ} (hr:0<r) (hs:0<s)
    (hg:s^2+g^2=1) {f:E→E} (hf:ContDiff ℝ ∞ f) (e:E) (n:ℕ) (C D:ℝ)
    (hC:∀ z:E,(∑ I:Fin (n+1)→ι,(entry f X (r*g) e I z)^2)≤C)
    (hD:∀ z:E,(∑ I:Fin (n+2)→ι,(entry f X (r*g) e I z)^2)≤D) :
    let W := obsPotential μ X r g s
    let ν := (linearObservationJoint μ X r g s).fst
    let R := fun (I:Fin n→ι) (i:ι)=>entry f X (r*g) e (Fin.cons i I)
    (∀ I,MemLp (WeightedRowBochner.divergence W (R I)) 2 ν) ∧
    (∑ I,∫ z,(WeightedRowBochner.divergence W (R I) z)^2 ∂ν)≤ s⁻¹^2*C+(r*g)^2*D := by
  intro W ν R
  let t := r*g
  let : IsProbabilityMeasure (linearObservationJoint μ X r g s) := scalarObservation_probability μ X hr g s
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hi_aux {m:ℕ} (I:Fin m→ι) (c:ℝ) (hc:∀ z:E,(∑ J:Fin m→ι,(entry f X t e J z)^2)≤c) :
      MemLp (entry f X t e I) 2 ν := by
    have hm := (entry_smooth hf X t e I).continuous
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    exact (integrable_const c).mono' (hm.pow 2).aestronglyMeasurable (ae_of_all _ fun z=>by
      change ‖(entry f X t e I z)^2‖≤c
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (f:=fun J=>(entry f X t e J z)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ I)).trans (hc z))
  have hi (I:Fin n→ι) (i:ι) : MemLp (R I i) 2 ν := hi_aux (Fin.cons i I) C hC
  have hd (I:Fin n→ι) (i j:ι) : MemLp (partialD j (R I i)) 2 ν := by
    rw [show partialD j (R I i)=(fun z=>t*(entry f X t e (Fin.cons j (Fin.cons i I)) z)) from
      funext (fun z=>entry_deriv hf X t e _ j z)]
    exact (hi_aux _ D hD).const_mul t
  have hbo (I:Fin n→ι) := actual_observation_bochner μ X hr hs hg (R I)
    (fun i=>entry_smooth hf X _ e _) (hi I) (hd I)
  refine ⟨fun I=>(hbo I).1,?_⟩
  have hh := Finset.sum_le_sum (s:=univ) (fun I _=>(hbo I).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  apply hh.trans
  have hfirst : (∑ (I:Fin n→ι),∑ i,∫ z,(R I i z)^2 ∂ν)≤C := by
    have hI (I:Fin n→ι) (i:ι) := (hi I i).integrable_sq
    have hpt (z:E) : (∑ I:Fin n→ι,∑ i,(R I i z)^2)≤C := by
      change (∑ I:Fin n→ι,∑ i:ι,(entry f X t e (Fin.cons i I) z)^2)≤C
      rw [cons_sum_aux (fun I:Fin (n+1)→ι=>(entry f X t e I z)^2)];exact hC z
    have h := integral_mono (integrable_finsetSum univ (fun I _=>integrable_finsetSum univ (fun i _=>hI I i))) (integrable_const C) hpt
    rw [integral_finsetSum univ (fun I _=>integrable_finsetSum univ (fun i _=>hI I i)),integral_const,probReal_univ,one_smul] at h
    simp_rw [integral_finsetSum univ (fun i _=>hI _ i)] at h
    exact h
  apply add_le_add (mul_le_mul_of_nonneg_left hfirst (sq_nonneg _))
  have hz (I:Fin n→ι) (i j:ι) := (hd I i j).integrable_sq
  have hI (I:Fin n→ι) (i:ι) : Integrable (fun z=>∑ j,(partialD j (R I i) z)^2) ν :=
    integrable_finsetSum univ (fun j _=>hz I i j)
  have hII (I:Fin n→ι) : Integrable (fun z=>∑ i,∑ j,(partialD j (R I i) z)^2) ν :=
    integrable_finsetSum univ (fun i _=>hI I i)
  have hpt (z:E) : (∑ I,∑ i,∑ j,(partialD j (R I i) z)^2)≤t^2*D := by
    change (∑ I:Fin n→ι,∑ i:ι,∑ j:ι,(partialD j (entry f X t e (Fin.cons i I)) z)^2)≤_
    simp_rw [entry_deriv hf,mul_pow]
    simp only [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [cons_sum_aux (fun I:Fin (n+1)→ι=>∑ j,(entry f X t e (Fin.cons j I) z)^2),cons_sum_aux (fun I:Fin (n+2)→ι=>(entry f X t e I z)^2)]
    exact hD z
  have h := integral_mono (integrable_finsetSum univ (fun I _=>hII I)) (integrable_const _) hpt
  rw [integral_finsetSum univ (fun I _=>hII I),integral_const,probReal_univ,one_smul] at h
  simp_rw [integral_finsetSum univ (fun i _=>hI _ i),integral_finsetSum univ (fun j _=>hz _ _ j)] at h
  exact h

/-- A whole positive-width layer of the full physical Gibbs spatial
force jet has the manuscript Gaussian energy cap after one divergence.
No tensor bound, growth condition, or assumed integrability is left. -/
theorem actual_flux_word_price {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X e:E) {r g s:ℝ} (hr:0<r) (hs:0<s) (hg:s^2+g^2=1) (n:ℕ) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F (r*s)
    let W := obsPotential (gibbs F) X r g s
    let ν := (linearObservationJoint (gibbs F) X r g s).fst
    let R := fun (I:Fin n→ι) (i:ι)=>entry f X (r*g) e (Fin.cons i I)
    let c := fun m:ℕ=>(m.factorial:ℝ)*(a:ℝ)*2^m*(r*s)/(r*s)^m
    (∀ I,MemLp (WeightedRowBochner.divergence W (R I)) 2 ν) ∧
    (∑ I,∫ z,(WeightedRowBochner.divergence W (R I) z)^2 ∂ν)≤
      (s⁻¹^2*(c (n+1))^2+(r*g)^2*(c (n+2))^2)*‖e‖^2 := by
  intro F f W ν R c
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.2
    intro y
    have h := contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
    exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (r*s,y)∈Ioi (0:ℝ) ×ˢ (univ:Set E) from ⟨mul_pos hr hs,trivial⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  have hrow (m:ℕ) (hm:0<m) (z:E) : (∑ I:Fin m→ι,(entry f X (r*g) e I z)^2)≤(c m)^2*‖e‖^2 :=
    actual_spatial_row_energy hk ha hU hsc hLip x₀ hmode (mul_pos hr hs) _ e hm
  have hh := flux_word_price (μ:=gibbs F) X hr hs hg hf e n _ _ (hrow _ (by omega)) (hrow _ (by omega))
  exact ⟨hh.1,hh.2.trans_eq (by ring)⟩

end
end ColdStartV13.VisitSpatialFluxEnergy
