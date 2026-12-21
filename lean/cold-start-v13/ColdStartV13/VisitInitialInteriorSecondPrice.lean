import ColdStartV13.VisitInitialSecondFluxPhysical
import ColdStartV13.VisitLinearFluxPricing
import ColdStartV13.VisitForceSquareGradient
import ColdStartV13.VisitForceFluxGradient
namespace ColdStartV13.VisitInitialInteriorSecondPrice
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing
open ColdStartV13.GainActualForwardClock ColdStartV13.VisitSpatialFluxEnergy ColdStartV13.VisitObservationBochner ColdStartV13.VisitObservationBochnerClosure
open ColdStartV13.VisitInitialSecondFluxPhysical ColdStartV13.VisitLinearFluxPricing ColdStartV13.VisitForceFluxGradient ColdStartV13.VisitForceSquareGradient
open ColdStartV13.VisitInitialLieForce ColdStartV13.VisitInitialDivergenceTower ColdStartV13.VisitInitialObservationPotential
open private ColdStartV13.VisitForceSquareGradient.all_one ColdStartV13.VisitForceSquareGradient.oneWord from ColdStartV13.VisitForceSquareGradient
open private ColdStartV13.VisitSpatialFluxEnergy.entry_smooth from ColdStartV13.VisitSpatialFluxEnergy
open private ColdStartV13.GaussianSobolev.partial_contDiff from ColdStartV13.GaussianSobolev
open scoped NNReal ContDiff Topology
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

/-- Original-C¹ prior, arbitrary centre, literal regularized seed force:
positive-time second material jet priced in the true observation law,
without assuming a fitted interpolant or any integrability of jets. -/
theorem actual_second_jet_row {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (k:ι) (v:ℝ) (hv:(v/2)^2<1) (hne:v≠0) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let g := v/2
    let s := Real.sqrt (1-g^2)
    let ν := (linearObservationJoint (gibbs F) X 1 g s).fst
    let c := fun m:ℕ=>(m.factorial:ℝ)*(a:ℝ)*2^m*s/s^m
    let Z := fun z:E=>jet f X 2 (v,z) k
    let L₀ := s⁻¹^2*(c 2)^2+g^2*(c 3)^2
    let L₁ := 2*(s⁻¹^2*(g^2*(c 3)^2)+g^4*(c 4)^2+(2*(1+g^4*(2*(a:ℝ))^2))*(c 2)^2)
    let C := 2*(1/4:ℝ)^2
    let D := 2*(3*g/4)^2
    MemLp Z 2 ν ∧ (∫ z,(Z z)^2 ∂ν)≤s⁻¹^2*(C*L₀+D*(c 1)^4)+
      C*L₁+D*(g^2*(4*(c 1)^2*(c 2)^2)) := by
  intro F f g s ν c Z L₀ L₁ C D
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let : IsProbabilityMeasure (linearObservationJoint (gibbs F) X 1 g s) := scalarObservation_probability _ X zero_lt_one g s
  let : IsProbabilityMeasure ν := by dsimp [ν];infer_instance
  have hs : 0<s := Real.sqrt_pos.mpr (sub_pos.mpr hv)
  have hsg : s^2+g^2=1 := by rw [show s^2=1-g^2 from Real.sq_sqrt (sub_nonneg.mpr hv.le)];ring
  let W:=obsPotential (gibbs F) X 1 g s
  let e:=basisDir k
  have hen:‖e‖=1 := by simp [e,basisDir]
  let A:=fun (j i:ι)=>entry (f s) X g (basisDir j) (fun _:Fin 1=>i)
  let B:=fun (i:ι) (z:E)=>∑ j,A j i z*A k j z
  let Q:=fun (I:Fin 1→ι)=>WeightedRowBochner.divergence W (fun j=>entry (f s) X g e (Fin.cons j I))
  let q:=fun i=>Q (fun _:Fin 1=>i)
  let R:=fun (i:ι) (z:E)=>advance (drift F X) (kernel f X k) 1 i (v,z)
  have hR (i:ι) : R i=fun z=>(1/4:ℝ)*q i z+(3*g/4)*B i z :=
    actual_flux_physical hk ha hU hsc hLip x₀ hmode X k i v hv hne
  have hf : ContDiff ℝ ∞ (f s) := by
    apply contDiff_iff_contDiffAt.2;intro y
    have h:=contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
    exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (s,y)∈Ioi (0:ℝ) ×ˢ (univ:Set E) from ⟨hs,trivial⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  have hA (j i:ι):ContDiff ℝ 2 (A j i):=ColdStartV13.VisitSpatialFluxEnergy.entry_smooth hf X g (basisDir j) _
  have hB (i:ι):ContDiff ℝ 2 (B i):=ContDiff.sum fun j _=>(hA j i).mul (hA k j)
  have hq (i:ι):ContDiff ℝ 1 (q i) := by
    let V:=fun j:ι=>entry (f s) X g e (Fin.cons j (fun _:Fin 1=>i))
    have hW:=obs_contDiff (gibbs F) X g zero_lt_one hs
    change ContDiff ℝ 1 (fun z:E=>∑ j:ι,WeightedRowBochner.adjoint W j (V j) z)
    apply ContDiff.sum fun j _=>?_
    have hV:ContDiff ℝ 2 (V j):=ColdStartV13.VisitSpatialFluxEnergy.entry_smooth hf X g e _
    exact ((ColdStartV13.GaussianSobolev.partial_contDiff (k:=1) hW j).mul (hV.of_le (by norm_num))).sub
      (ColdStartV13.GaussianSobolev.partial_contDiff (k:=1) hV j)
  have hQ₀ := actual_flux_word_price hk ha hU hsc hLip x₀ hmode X e zero_lt_one hs hsg 1
  have hQ₁ := actual_flux_word_gradient hk ha hU hsc hLip x₀ hmode X e zero_lt_one hs hsg 1
  simp only [one_mul,hen,one_pow,mul_one] at hQ₀ hQ₁
  have Q₀ : (∑ i,∫ z,(q i z)^2 ∂ν)≤L₀ := by
    exact (ColdStartV13.VisitForceSquareGradient.all_one (fun I=>∫ z,(Q I z)^2 ∂ν)).trans_le hQ₀.2
  have Q₁ : (∑ p:ι×ι,∫ z,(partialD p.2 (q p.1) z)^2 ∂ν)≤L₁ := by
    rw [Fintype.sum_prod_type]
    exact (ColdStartV13.VisitForceSquareGradient.all_one (fun I=>∑ j,∫ z,(partialD j (Q I) z)^2 ∂ν)).trans_le hQ₁.2
  have hSB (z:E) := actual_squared_jacobian hk ha hU hsc hLip x₀ hmode X hs g z e
  have B₀ := capped_family ν B (fun i=>(hB i).continuous) (C:=(c 1)^4) (fun z=> by
    have h: (∑ i,(B i z)^2)≤(c 1)^4*‖e‖^2:=(hSB z).1
    simpa only [hen,one_pow,mul_one] using h)
  let dB := fun (p:ι×ι)=>partialD p.2 (B p.1)
  have B₁ := capped_family ν dB (fun p=>(ColdStartV13.GaussianSobolev.partial_contDiff (k:=1) (hB p.1) p.2).continuous)
    (C:=g^2*(4*(c 1)^2*(c 2)^2)) (fun z=>by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      have h: (∑ l,∑ i,(partialD l (B i) z)^2)≤g^2*(4*(c 1)^2*(c 2)^2*‖e‖^2):=(hSB z).2
      simpa only [hen,one_pow,mul_one] using h)
  have dR (i j:ι) : partialD j (R i) = fun z=>(1/4:ℝ)*partialD j (q i) z+(3*g/4)*partialD j (B i) z := by
    rw [hR]
    funext z
    have h₁ := ((hq i).differentiable one_ne_zero z).hasFDerivAt.const_mul (1/4:ℝ)
    have h₂ := ((hB i).differentiable (by norm_num) z).hasFDerivAt.const_mul (3*g/4)
    exact congrArg (fun L:E→L[ℝ]ℝ=>L (basisDir j)) (h₁.add h₂).fderiv
  have K₀ := priced_sum ν q B (1/4:ℝ) (3*g/4) (fun i=>hQ₀.1 _) B₀.1 Q₀ B₀.2
  have K₁ := priced_sum ν (fun p:ι×ι=>partialD p.2 (q p.1)) dB (1/4:ℝ) (3*g/4) (fun p=>hQ₁.1 _ _) B₁.1 Q₁ B₁.2
  have hH := actual_jet_row_energy hk ha hU hsc hLip x₀ hmode X k 1 v hv
    (fun i=>by change MemLp (R i) 2 ν;rw [hR];exact K₀.1 i)
    (fun i j=>by change MemLp (partialD j (R i)) 2 ν;rw [dR];exact K₁.1 (i,j))
  refine ⟨hH.1,hH.2.trans ?_⟩
  have A₀ : (∑ i,∫ z,(R i z)^2 ∂ν)≤ C*L₀+D*(c 1)^4 := by
    simp_rw [hR]
    exact K₀.2.trans_eq (by dsimp [C,D];ring)
  have A₁ : (∑ i,∑ j,∫ z,(partialD j (R i) z)^2 ∂ν)≤ C*L₁+D*(g^2*(4*(c 1)^2*(c 2)^2)) := by
    simp_rw [dR]
    rw [←Fintype.sum_prod_type (fun p:ι×ι=>∫ z,((1/4:ℝ)*partialD p.2 (q p.1) z+(3*g/4)*partialD p.2 (B p.1) z)^2 ∂ν)]
    exact K₁.2.trans_eq (by dsimp [C,D];ring)
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left A₀ (sq_nonneg _)) A₁

end
end ColdStartV13.VisitInitialInteriorSecondPrice
#print axioms ColdStartV13.VisitInitialInteriorSecondPrice.actual_second_jet_row

