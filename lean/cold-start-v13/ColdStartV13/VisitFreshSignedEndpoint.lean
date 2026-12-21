import ColdStartV13.VisitFreshAutomaticRMS
import ColdStartV13.VisitFreshSignedPolynomial
import ColdStartV13.VisitFreshSignedFit
import ColdStartV13.VisitFreshPhysicalSkewCaps
import ColdStartV13.VisitFreshNativeClockCaps
namespace ColdStartV13.VisitFreshSignedEndpoint
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshFittedClock
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.GainSkewScalar ColdStartV13.VisitFreshPhysicalSkewCaps
open ColdStartV13.VisitFreshNativeClockCaps ColdStartV13.VisitFreshSignedFit
open scoped ContDiff NNReal
noncomputable section
variable {r : ℝ}
def read {E : Type*} (φ : E≃E) (b terminal : Bool) (p : E×E) : E :=
  if b then p.2 else if terminal then φ p.1 else p.1

/-- The actual two-clock fresh signed-error estimate, coordinate by coordinate.
The two comparator RMS inputs are exactly the path and time-derivative parts
of the independent-fresh-fit lemma. No spatial mark, transport growth,
regularity, integration-by-parts or noncompact tail input remains. -/
theorem actual {B K s d : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (x : V (Fin d)) :
    let E := V (Fin d)
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let p := s*B
    let q := Precision.q B K
    let a := Precision.a B K
    let L := (Precision.bits B K s:ℝ)
    let gain := VisitShift.endpoint (q^2)
    let c := (1/2:ℝ)
    let μ := gibbs (scaledPotential U a)
    let Γ := (stdGaussian E).prod (stdGaussian E)
    let J := VisitFreshSignedPolynomial.poly d p q L
    ∃ S : E×E→ℝ→E, ∃ φ : E≃E, (∀ w,φ w=S (x,w) gain) ∧
      (∀ v,S v 0=v.2 ∧ ∀ t∈Icc 0 gain,HasDerivWithinAt (S v)
        (-r • axisForce μ (scaledPotential U a) r v.1 t (S v t)) (Icc 0 gain) t) ∧
      let M := fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b=>S (b,w) gain) x))
      let Q := fun w=>axisForce μ (scaledPotential U a) r x gain (φ w)
      let V := fun z : E×E=>c • (M z.1 z.2,meanForce μ (scaledPotential U a) r x-Q z.1)
      ∃ Ψ : ℝ→(E×E)→E×E, (∀ z,Ψ 0 z=z) ∧ ∀ u∈Icc (0:ℝ) 1,
        Γ.map (Ψ u)=Γ ∧ (∀ z, HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        ∀ b terminal : Bool,
          let Φ := clock b terminal F hr hr1 x u
          let dΦ := fun z=>deriv (fun v=>clock b terminal F hr hr1 x v z) u
          let χ := read φ b terminal
          let P := χ ∘ Ψ u
          let dP := fun z=>fderiv ℝ χ (Ψ u z) (V (Ψ u z))
          let D := fun z=>Φ z-P z
          let dD := fun z=>dΦ z-dP z
          let Δ := fun z=>dΦ z-fderiv ℝ Φ z (V z)
          (∀ z, HasDerivAt (fun t=>χ (Ψ t z)) (dP z) u) ∧
          MemLp D 2 Γ ∧ MemLp dD 2 Γ ∧ MemLp Δ 2 Γ ∧
          ‖∫ z,dΦ z ∂Γ‖^2 ≤ (∫ z,‖Δ z‖^2 ∂Γ) ∧
          (∫ z,‖Δ z‖^2 ∂Γ) ≤ (∫ z,‖dD z‖^2 ∂Γ)+
              2*sqrt (∫ z,‖D z‖^2 ∂Γ)*(J*sqrt (2*VisitFreshMomentPrices.price d 4)) := by
  intro E F p q a L gain c μ Γ J
  let σ := r*(q^2/2)
  let C := fun n : ℕ=>a*rowBound p q*(16*r)^n*σ/σ^n
  let K₁ := 1+3*C 1
  let K₂ := 18*C 2
  let Kt := 3*velocityScale p q L*C 1
  let A := fieldPrice d a r gain c
  let B' := derivPrice d a r gain c
  have hq := (scheduled_row_inputs hB hK hdy hCut).2.1
  have hq1 := (scheduled_row_inputs hB hK hdy hCut).2.2.1
  have ha : 0<a := Precision.a_pos (by omega)
  have ha8 : a≤1/8 := by
    change q^B≤1/8
    calc _ ≤ q^3 := pow_le_pow_of_le_one hq.le (hq1.trans (by norm_num)) (by omega)
         _ ≤ ((1/2):ℝ)^3 := pow_le_pow_left₀ hq.le hq1 _
         _ = _ := by norm_num
  have hqs : q^2≤1/2 := F.q_ceil
  have hq0 : 0<q^2 := sq_pos_of_pos hq
  have hdiff : 0<1-(q^2)^2 := by nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hqs)]
  have hg : 0<gain := Real.sqrt_pos.mpr hdiff
  have hg1 : gain<1 := by
    have hsq : gain^2=1-(q^2)^2 := Real.sq_sqrt hdiff.le
    nlinarith [sq_pos_of_pos hq0]
  have hsmall : a*(r*gain)^2≤1/8 :=
    (mul_le_of_le_one_right ha.le (pow_le_one₀ (mul_nonneg hr.le hg.le)
      ((mul_le_of_le_one_right hr.le hg1.le).trans hr1))).trans ha8
  obtain ⟨S,φ,hφ,hS,hφC,hV,hA,hB',Ψ,h0,hJ,hprev⟩ := VisitFreshPhysicalSkewCaps.actual hk ha hr hr1
    (show 0<c by norm_num [c]) hU hsc hLip x₀ hmode hg hg1 hsmall x
  refine ⟨S,φ,hφ,hS,?_⟩
  intro M Q V
  refine ⟨Ψ,h0,fun u hu=>⟨(hprev u hu).1,fun z=>((hprev u hu).2.2 z).1,?_⟩⟩
  intro b terminal Φ dΦ χ P dP D dD Δ
  have hχ : ContDiff ℝ 1 χ := by
    cases b
    · cases terminal
      · exact contDiff_fst
      · exact (hφC.of_le (by norm_num : (1:ℕ∞ω)≤2)).comp contDiff_fst
    · exact contDiff_snd
  have hrow := rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode b terminal x hu
  have hc (z : W d) := native hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode b terminal x hu z
  constructor
  · intro z
    change HasDerivAt (χ ∘ fun t=>Ψ t z) (fderiv ℝ χ (Ψ u z) (V (Ψ u z))) u
    exact ((hχ.differentiable one_ne_zero) (Ψ u z)).hasFDerivAt.comp_hasDerivAt u ((hprev u hu).2.2 z).1
  · have hφL := (VisitFreshSkewBounds.native hk ha hr hr1 hU hsc hLip x₀ hmode hg hg1 S hS x φ hφ).2.1
    obtain ⟨k,hk'⟩ : ∃ k : ℝ≥0,LipschitzWith k χ := by
      cases b
      · cases terminal
        · exact ⟨_,(ContinuousLinearMap.fst ℝ E E).lipschitzWith⟩
        · exact ⟨_,hφL.comp (ContinuousLinearMap.fst ℝ E E).lipschitzWith⟩
      · exact ⟨_,(ContinuousLinearMap.snd ℝ E E).lipschitzWith⟩
    have hpres : MeasurePreserving (Ψ u) Γ Γ := ⟨(hprev u hu).2.1.continuous.measurable,(hprev u hu).1⟩
    obtain ⟨hD,hdD⟩ := VisitFreshAutomaticRMS.diffs Γ Φ dΦ χ V (Ψ u) hpres hV.continuous hχ hk'
      A K₁ Kt hA (hrow.1.differentiable (by simp)) (hrow.2.1.differentiable (by simp))
      (fun z=>(hc z).1) (fun z=>(hc z).2.2)
    obtain ⟨hΔ,hE⟩ := from_fit Γ V hV Ψ h0 hJ hprev u hu χ Φ dΦ hχ (hrow.1.of_le (by simp)) (hrow.2.1.of_le (by simp))
      K₁ K₂ Kt A B' (fun z=>(hc z).1) (fun z=>(hc z).2.1) (fun z=>(hc z).2.2) hA hB' hD hdD
    refine ⟨hD,hdD,hΔ,VisitFreshSignedMean.actual Γ V hV.continuous Ψ h0 hJ hprev Φ dΦ (hrow.1.of_le (by simp))
      (hrow.2.1.of_le (by simp)) K₁ Kt (fun z=>(hc z).1) (fun z=>(hc z).2.2) hΔ,?_⟩
    have hR := (local_clock_gain hq0 hqs).2.2
    have hJp := VisitFreshSignedPolynomial.full ha.le (ha8.trans (by norm_num)) hr hr1 hg.le hg1.le hq hR
      (by norm_num [c] : 0≤c) (by norm_num [c] : c≤1) (by dsimp [L]; positivity : 0≤L) d p
    let j := Kt*A+K₁*B'*A+K₂*A^2
    have hj : 0≤j ∧ j≤J := hJp
    have h4 := VisitFreshMomentPrices.pair (E:=E) 4
    rw [show Module.finrank ℝ E=d from finrank_euclideanSpace_fin] at h4
    apply hE.trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show Kt*A+K₁*B'*A+K₂*A^2=j from rfl,sqrt_mul (sq_nonneg j),sqrt_sq hj.1]
    exact mul_le_mul hj.2 (sqrt_le_sqrt h4) (sqrt_nonneg _) (hj.1.trans hj.2)
#print axioms actual
end
end ColdStartV13.VisitFreshSignedEndpoint
