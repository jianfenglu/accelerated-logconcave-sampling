import ColdStartV13.VisitGradientDivergence
import ColdStartV13.VisitObservationScoreJacobian
import ColdStartV13.VisitSpatialFluxEnergy
namespace ColdStartV13.VisitForceFluxGradient
open MeasureTheory ProbabilityTheory Finset Set Filter InnerProductSpace
open ColdStartV13.VisitObservationBochner ColdStartV13.VisitObservationBochnerClosure ColdStartV13.ForceMixing
open ColdStartV13.VisitSpatialJetEnergy ColdStartV13.VisitSpatialFluxEnergy ColdStartV13.VisitObservationScoreJacobian
open ColdStartV13.VisitGradientDivergence ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.GainActualForwardClock
open private ColdStartV13.VisitSpatialFluxEnergy.entry_deriv ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux from ColdStartV13.VisitSpatialFluxEnergy
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

private theorem word_smooth {f:E→E} (hf:ContDiff ℝ ∞ f) (X:E) (t:ℝ) (e:E)
    {n:ℕ} (I:Fin n→ι) : ContDiff ℝ 3 (entry f X t e I) :=
  ((innerSL ℝ e).comp (ContinuousMultilinearMap.apply ℝ (fun _:Fin n=>E) E (fun i=>basisDir (I i)))).contDiff.comp
    ((hf.iteratedFDeriv_right (m:=3) (by simp)).comp (show ContDiff ℝ 3 (fun z:E=>X+t • z) by fun_prop))
private theorem finite_word_cap (ν:Measure E) [IsProbabilityMeasure ν] {f:E→E} (hf:ContDiff ℝ ∞ f)
    (X:E) (t:ℝ) (e:E) {n:ℕ} {C:ℝ}
    (h:∀ z:E, (∑ I:Fin n→ι,(entry f X t e I z)^2)≤C) :
    (∀ I:Fin n→ι, MemLp (entry f X t e I) 2 ν) ∧
      (∑ I:Fin n→ι, ∫ z,(entry f X t e I z)^2 ∂ν)≤C := by
  have hLp (I:Fin n→ι) : MemLp (entry f X t e I) 2 ν := by
    have hc := (word_smooth hf X t e I).continuous
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    refine (integrable_const C).mono' (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    change ‖(entry f X t e I z)^2‖≤C
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f:=fun J=>(entry f X t e J z)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ I)).trans (h z)
  have H := integral_mono (integrable_finsetSum univ (fun I _=>(hLp I).integrable_sq)) (integrable_const C) h
  rw [integral_finsetSum univ (fun I _=>(hLp I).integrable_sq),integral_const,probReal_univ,one_smul] at H
  exact ⟨hLp,H⟩

/-- The entire gradient of the once-diverged physical spatial tensor,
in joint energy over all free coordinate words, uniformly without a
power of the dimension. Supply only the manuscript prior data. -/
theorem actual_flux_word_gradient {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X e:E) {r g s:ℝ} (hr:0<r) (hs:0<s) (hg:s^2+g^2=1) (n:ℕ) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F (r*s)
    let W := obsPotential (gibbs F) X r g s
    let ν := (linearObservationJoint (gibbs F) X r g s).fst
    let t := r*g
    let R := fun (I:Fin n→ι) (i:ι)=>entry f X t e (Fin.cons i I)
    let q := fun I j=>partialD j (WeightedRowBochner.divergence W (R I))
    let c := fun m:ℕ=>((m.factorial:ℝ)*(a:ℝ)*2^m*(r*s)/(r*s)^m)^2*‖e‖^2
    (∀ I j,MemLp (q I j) 2 ν) ∧ (∑ I,∑ j,∫ z,(q I j z)^2 ∂ν)≤
      2*(s⁻¹^2*(t^2*c (n+2))+t^4*c (n+3) + (2*(1+t^4*(2*(a:ℝ))^2))*c (n+1)) := by
  intro F f W ν t R q c
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let : IsProbabilityMeasure (linearObservationJoint (gibbs F) X r g s) := scalarObservation_probability _ X hr g s
  let : IsProbabilityMeasure ν := by dsimp [ν];infer_instance
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.2; intro y
    have h := contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
    exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (r*s,y)∈Ioi (0:ℝ) ×ˢ (univ:Set E) from ⟨mul_pos hr hs,trivial⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  let L := fun {m:ℕ} (I:Fin m→ι)=>entry f X t e I
  have cap (m:ℕ) (hm:0<m) := finite_word_cap ν hf X t e (n:=m) (C:=c m)
    (fun z=>actual_spatial_row_energy hk ha hU hsc hLip x₀ hmode (mul_pos hr hs) _ e hm)
  let M := 2*(1+t^4*(2*(a:ℝ))^2)
  have hM : 0≤M := by unfold M;positivity
  have hmat (z:E) (v:ι→ℝ) : (∑ j,(∑ i,partialD j (partialD i W) z*v i)^2)≤M*(∑ i,(v i)^2) := by
    have hv := actual_score_matrix_energy hk ha hU hsc hLip x₀ hmode X hr hs g z (WithLp.toLp 2 v)
    rw [EuclideanSpace.real_norm_sq_eq] at hv;exact hv
  have HD {m:ℕ} (I:Fin m→ι) (j:ι) : partialD j (L I)=(fun z=>t*L (Fin.cons j I) z) :=
    funext (fun z=>ColdStartV13.VisitSpatialFluxEnergy.entry_deriv hf X t e I j z)
  have HD₂ {m:ℕ} (I:Fin m→ι) (j l:ι) : partialD l (partialD j (L I))=(fun z=>t^2 *L (Fin.cons l (Fin.cons j I)) z) := by
    rw [HD]
    funext z
    have h := (word_smooth hf X t e (Fin.cons j I)).differentiable (by norm_num) z
    change fderiv ℝ (fun y=>t*L (Fin.cons j I) y) z (basisDir l)=_
    rw [fderiv_const_mul h,smul_apply]
    change t*partialD l (L (Fin.cons j I)) z=_
    rw [HD];ring
  have h₀ (I:Fin n→ι) (i:ι) : MemLp (R I i) 2 ν := (cap (n+1) (by omega)).1 _
  have h₁ (I:Fin n→ι) (j i:ι) : MemLp (partialD j (R I i)) 2 ν := by
    change MemLp (partialD j (L (Fin.cons i I))) 2 ν;rw [HD];exact ((cap (n+2) (by omega)).1 _).const_mul t
  have h₂ (I:Fin n→ι) (l j i:ι) : MemLp (partialD l (partialD j (R I i))) 2 ν := by
    change MemLp (partialD l (partialD j (L (Fin.cons i I)))) 2 ν;rw [HD₂];exact ((cap (n+3) (by omega)).1 _).const_mul (t^2)
  have H (I:Fin n→ι) := gradient_divergence_price (gibbs F) X hr hs hg (R I)
      (fun i=>word_smooth hf X t e _) M hmat (h₀ I) (h₁ I) (h₂ I)
  refine ⟨fun I j=>(H I).1 j,?_⟩
  let mass := fun {m:ℕ} (I:Fin m→ι)=> ∫ z,(L I z)^2 ∂ν
  have E₀ : (∑ I,∑ i,∫ z,(R I i z)^2 ∂ν) ≤ c (n+1) := by
    change (∑ I:Fin n→ι,∑ i,mass (Fin.cons i I))≤_
    rw [ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux (fun I:Fin (n+1)→ι=>mass I)]
    exact (cap (n+1) (by omega)).2
  have E₁ : (∑ I,∑ j,∑ i,∫ z,(partialD j (R I i) z)^2 ∂ν)≤t^2*c (n+2) := by
    change (∑ I:Fin n→ι,∑ j,∑ i,∫ z,(partialD j (L (Fin.cons i I)) z)^2 ∂ν)≤_
    simp_rw [HD,mul_pow,integral_const_mul]
    simp only [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change (∑ I:Fin n→ι,∑ j,∑ i,mass (Fin.cons j (Fin.cons i I)))≤_
    simp_rw [Finset.sum_comm (f:=fun j i=>mass (Fin.cons j (Fin.cons i _)))]
    rw [ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux (fun I:Fin (n+1)→ι=>∑ j,mass (Fin.cons j I)),
      ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux (fun I:Fin (n+2)→ι=>mass I)]
    exact (cap (n+2) (by omega)).2
  have E₂ : (∑ I,∑ j,∑ i,∑ l,∫ z,(partialD l (partialD j (R I i)) z)^2 ∂ν)≤t^4*c (n+3) := by
    change (∑ I:Fin n→ι,∑ j,∑ i,∑ l,∫ z,(partialD l (partialD j (L (Fin.cons i I))) z)^2 ∂ν)≤_
    simp_rw [HD₂,mul_pow,integral_const_mul]
    simp only [←Finset.mul_sum,←pow_mul]
    apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤t^4 by positivity)
    change (∑ I:Fin n→ι,∑ j,∑ i,∑ l,mass (Fin.cons l (Fin.cons j (Fin.cons i I))))≤_
    simp_rw [Finset.sum_comm (f:=fun j i=>∑ l,mass (Fin.cons l (Fin.cons j (Fin.cons i _))))]
    rw [ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux (fun I:Fin (n+1)→ι=>∑ j,∑ l,mass (Fin.cons l (Fin.cons j I))),
      ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux (fun I:Fin (n+2)→ι=>∑ l,mass (Fin.cons l I)),
      ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux (fun I:Fin (n+3)→ι=>mass I)]
    exact (cap (n+3) (by omega)).2
  have hh := Finset.sum_le_sum (s:=univ) (fun I _=>(H I).2)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hh
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left E₁ (sq_nonneg _)) E₂)
    (mul_le_mul_of_nonneg_left E₀ hM)) (by norm_num)

end
end ColdStartV13.VisitForceFluxGradient

#print axioms ColdStartV13.VisitForceFluxGradient.actual_flux_word_gradient
