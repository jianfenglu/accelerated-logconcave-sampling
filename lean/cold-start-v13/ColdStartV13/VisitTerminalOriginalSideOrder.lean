import ColdStartV13.VisitTerminalNativeImpulseEnvelope
import ColdStartV13.VisitTerminalObservedRetainedSigned
namespace ColdStartV13.VisitTerminalOriginalSideOrder
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalObservedSignedPayload (pull)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.Reuse.Samplinglib.RadonNikodym (measurableEquiv_map_withDensity)
open scoped ContDiff ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {X K E:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup E][NormedSpace ℝ E]
local notation "S" => (X×X)×K
local notation "T" => X×(X×K)
local notation "V₀" => (Measure.prod (Measure.prod (MeasureTheory.volume:Measure X) (MeasureTheory.volume:Measure X)) (MeasureTheory.volume:Measure K))
local notation "V₁" => (Measure.prod (MeasureTheory.volume:Measure X) (Measure.prod (MeasureTheory.volume:Measure X) (MeasureTheory.volume:Measure K)))

/-- Move the actual original fixed side N to the external kernel index,
without changing the original Y coordinates or the remaining nuisance bank. -/
def order:S≃L[ℝ]T:=
  ((ContinuousLinearEquiv.prodComm ℝ X X).prodCongr (ContinuousLinearEquiv.refl ℝ K)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ X X K)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] in
theorem original_apply(z:S):order z=(z.1.2,(z.1.1,z.2)):=rfl
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] in
theorem original_inv(z:T):order.symm z=((z.2.1,z.1),z.2.2):=rfl

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] in
theorem norm(z:S):‖order z‖=‖z‖:=by
  change max ‖z.1.2‖ (max ‖z.1.1‖ ‖z.2‖)=max (max ‖z.1.1‖ ‖z.1.2‖) ‖z.2‖
  rw [←max_assoc,max_comm ‖z.1.2‖ ‖z.1.1‖]

theorem volume_order:MeasurePreserving (order:S→T) V₀ V₁:=by
  exact (measurePreserving_prodAssoc (volume:Measure X) (volume:Measure X) (volume:Measure K)).comp
    ((Measure.measurePreserving_swap (μ:=(volume:Measure X)) (ν:=(volume:Measure X))).prod
      (MeasurePreserving.id (volume:Measure K)))

/-- The exact β=1 old Haar density retains both its all-order marked
ratios and its taper when only its literal coordinate order changes. -/
theorem actual (μ:Measure S)(p:S→ℝ)(hμ:μ=densityLaw V₀ p)
    (hp:ContDiff ℝ ω p)(hT:TameRatio p 1)(hpos:∀z,0<p z)(hR:Relative p p)
    (F:S→E)(hF:ContDiff ℝ ∞ F)(hFR:Relative F p):
    let p₀:=p ∘ (order.symm:T→S)
    let F₀:=F ∘ (order.symm:T→S)
    μ.map (order:S→T)=densityLaw V₁ p₀ ∧ ContDiff ℝ ω p₀ ∧ TameRatio p₀ 1 ∧
    Relative p₀ p₀ ∧ Relative F₀ p₀ ∧ (∀z,0<p₀ z) :=by
  intro p₀ F₀
  let A:=(order:S≃L[ℝ]T)
  let B:=A.symm.toContinuousLinearMap
  have nB(z:T):‖B z‖=‖z‖:=by simpa only [B,A,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using (norm (A.symm z)).symm
  have hb:‖B‖≤1:=B.opNorm_le_bound zero_le_one (fun z=>by rw [nB,one_mul])
  obtain ⟨hC,C,L,c,b,D,hC₀,hL,hc,hb',hD,hUp,hLo,hDr⟩:=hT
  have hC₀':ContDiff ℝ ω p₀:=hp.comp B.contDiff
  have ht:TameRatio p₀ 1:=by
    refine ⟨hC₀'.of_le (by simp),C,L,c,b,D,hC₀,hL,hc,hb',hD,?_,?_,?_⟩
    · intro z
      change p (B z)≤_
      rw [←nB z]
      exact hUp (B z)
    · intro z
      change _≤p (B z)
      rw [←nB z]
      exact hLo (B z)
    · intro z
      have hd:fderiv ℝ p₀ z=(fderiv ℝ p (B z)).comp B:=
        ((hC.differentiable_one (B z)).hasFDerivAt.comp z B.hasFDerivAt).fderiv
      rw [hd]
      have e:p₀ z=p (B z):=rfl
      rw [e,←nB z]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hb)).trans (hDr (B z))
  refine ⟨?_,hC₀',ht,pull (hp.of_le (by simp)) hR (fun z=>(hpos z).le) B,
    pull hF hFR (fun z=>(hpos z).le) B,fun z=>hpos (B z)⟩
  rw [hμ]
  unfold densityLaw
  have E:Measure.map (A:S→T) ((V₀).withDensity (ENNReal.ofReal ∘ p)) =
      ((V₀).map A).withDensity ((ENNReal.ofReal ∘ p) ∘ A.symm):=
    measurableEquiv_map_withDensity A.toHomeomorph.toMeasurableEquiv _
      hp.continuous.measurable.ennreal_ofReal
  change Measure.map (A:S→T) ((V₀).withDensity (ENNReal.ofReal ∘ p))=
    (V₁).withDensity ((ENNReal.ofReal ∘ p) ∘ A.symm)
  have hA:Measure.map (A:S→T) V₀=V₁:=volume_order.map_eq
  exact E.trans (congrArg (fun M:Measure T=>M.withDensity ((ENNReal.ofReal ∘ p) ∘ A.symm)) hA)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] in
theorem horizontal (p:S→ℝ)(z:T)(h:DifferentiableAt ℝ p (order.symm z))(i:X):
    fderiv ℝ (p ∘ (order.symm:T→S)) z (0,(i,0))=
      fderiv ℝ p (order.symm z) ((i,0),0):=by
  let B:T→L[ℝ]S:=(order:S≃L[ℝ]T).symm.toContinuousLinearMap
  have dB:HasFDerivAt (order.symm:T→S) B z:=B.hasFDerivAt
  have C:=(h.hasFDerivAt.comp z dB).fderiv
  rw [C]
  rfl
end
end ColdStartV13.VisitTerminalOriginalSideOrder
#print axioms ColdStartV13.VisitTerminalOriginalSideOrder.actual
