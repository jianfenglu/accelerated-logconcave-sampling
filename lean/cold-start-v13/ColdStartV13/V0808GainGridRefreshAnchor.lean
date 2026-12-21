import ColdStartV13.V0808GainGridBareMotion
import ColdStartV13.V0808GainGridRefreshLaw

namespace ColdStartV13.V0808GainGridRefreshAnchor
open Set Finset MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.V0808GainGridBareDirectional.Core (preadjoint)
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.V0808GainGridRefreshLaw
open ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitStackAuxiliaryWeightedN
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc Vsrc pick paid_components paid_coordinate direction_eq testDirection)
open ColdStartV13.V0808GainGridWideMark (energy pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.V0808GainGridNonzeroAdjoint (gauss phi)
open ColdStartV13.V0808GainGridPairGaussian (Y0 slots)
open ColdStartV13.V0808GainGridPairLog (pairMark)
open ColdStartV13.VisitStackPaidRiesz
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt)
open ColdStartV13.VisitCoefficientResidualMotion
open ColdStartV13.GaussianObservationTwo
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction
open scoped ContDiff ENNReal BigOperators RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

/-- Pure chart contribution of the exact same two-gain local mark,
obtained by zeroing only the actual W/G source covector. -/
def zeroSource (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (a : X×B) :
    (X×B)→L[ℝ]ℝ :=
  pairMark μ r g₁ g₂ θ a 0

def zeroTime (u : Icc (0:ℝ) 1) : Times := (u,⟨0,by simp⟩,⟨1/2,by norm_num⟩)

theorem native_gains (C : Data d) (k : Option (Cube C.p)) (u : Icc (0:ℝ) 1) :
    let τ := pairTimes (zeroTime u) k
    (pairG₁ C.q k=time C.p (C.q^2) τ.2.1) ∧
    (pairG₂ C.q C.L k=tilt (C.q^2) C.L τ.2.2) := by
  cases k with
  | none=>simp [pairTimes,pairG₁,pairG₂,zeroTime,time_zero,tilt]
  | some j=>exact ⟨rfl,rfl⟩
/-- At actual zero retained coefficients, the W/G refresh leaves
the entering centre and every ancestral address fixed. The normalized
residual on the refreshed pair is the genuine auxiliary source score. -/
theorem row (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p)
    (k : Option (Cube C.p)) (u : Icc (0:ℝ) 1) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let V₀ := pairTimes (zeroTime u) k
    let g₁ := pairG₁ C.q k
    let g₂ := pairG₂ C.q C.L k
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s 0)
    let P := localP (d:=d) j
    let T := chart C.frame r x i.val l j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L V₀))
    ∀(θ : X→B≃ᵐB) (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 V₀ α b)
      (w g : X) (y : ArraySpace (Total C.p C.H+1) d) (k₀ : Option Bool×Fin d),
      let y' := double j w g y
      let α := center C.frame x i.val l y
      let B₀ := Bsrc C x r g₁ g₂ i.val l j θ
      residual μ β e (B₀ k₀) (Nrow T P F k₀) y' =
        pairPaid r (zeroSource (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (α,w,g)) k₀.1 k₀.2 := by
  intro l r hr V₀ g₁ g₂ j β e P T F θ hθ w g y k₀ y' α B₀
  have hβ := (VisitCoefficientActiveBudget.physical_gain hp).2.2
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s 0
  have hcl : (fderiv ℝ T y').comp P.adjoint=P.comp P.adjoint := ContinuousLinearMap.ext (hclosed y')
  have hz : P.comp (lift e)=0 := by
    ext1 v
    change (localP (d:=d) j) (lift (full β (localRetained ζ j s 0)) v)=0
    simpa only [zero_mul,zero_smul] using (local_actual ζ j β s 0 v).1
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode (0:X) V₀ (0:W)).1
  have hF : ContDiff ℝ 2 F :=
    (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  have hC := V0808GainGridNonzeroAdjoint.compressed μ hβ e (B₀ k₀) T P F k₀ y'
    (hT.differentiable (by simp) y') hF hcl
  have hinner : inner ℝ (lift e (z μ β (normalizedRead β e y'))) (Nrow T P F k₀ y')=0 := by
    change inner ℝ (lift e (z μ β (normalizedRead β e y')))
      (P.adjoint (phi F k₀ (T y')))=0
    rw [P.adjoint_inner_right]
    have H := DFunLike.congr_fun hz (z μ β (normalizedRead β e y'))
    change P (lift e (z μ β (normalizedRead β e y')))=0 at H
    rw [H,inner_zero_left]
  rw [hinner,add_zero] at hC
  obtain ⟨hc,hw,hg⟩ := values C x i a w g y
  change center C.frame x i.val l y'=α at hc
  change readBlock (noise j).castSucc y'=w at hw
  change readBlock (active j).castSucc y'=g at hg
  have hP : P y'=slots w g := by
    simp only [P,localP,add_apply,ContinuousLinearMap.comp_apply,hw,hg,slots]
  have hTy : T y'=Y0 r α w g := by
    change includeBlock none (r⁻¹ • center C.frame x i.val l y')+P y'=_
    rw [hc,hP]
    rfl
  rw [hC,hTy,hP]
  have hB : B₀ k₀ y'=
      pick k₀ (preadjoint r g₁ g₂ (θ α)
        (meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) (r*GaussianObservationTwo.noiseScale g₁ g₂))
        α (meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r α) (w,g)) := by
    dsimp only [B₀,Bsrc,Vsrc]
    rw [hc,hw,hg]
  let S := zeroSource (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (α,w,g)
  let v := V0808GainGridNativePiola.direction r (basisDir k₀)
  let U := scaledPotential C.U C.a
  let q := meanForce (gibbs U) U (r*noiseScale g₁ g₂)
    (α+r • (g₁ • (θ α (w,g)).1+g₂ • (θ α (w,g)).2))
  let q₀ := meanForce (gibbs U) U r α
  have hB' : B₀ k₀ y'=
      inner ℝ (q-q₀) v.1+inner ℝ ((θ α (w,g)).1-w+(r*g₁) • q) v.2.1+
        inner ℝ ((θ α (w,g)).2-g+(r*g₂) • q) v.2.2 := by
    exact hB.trans (paid_components hr.1.ne' (q-q₀) q ((θ α (w,g)).1-w) ((θ α (w,g)).2-g) g₁ g₂ k₀)
  have hGa : S v=B₀ k₀ y'-gauss F P k₀ (Y0 r α w g) (slots w g) := by
    rw [hB',V0808GainGridPairGaussian.gaussian j F hF k₀ r α (w,g)]
    let J := V0808GainGridPairGaussian.tape F k₀ r α
    let A : ℝ := inner ℝ (q-q₀) v.1+inner ℝ ((θ α (w,g)).1-w+(r*g₁) • q) v.2.1+
      inner ℝ ((θ α (w,g)).2-g+(r*g₂) • q) v.2.2
    let D : ℝ := inner ℝ w (J (w,g)).1+inner ℝ g (J (w,g)).2-
      LinearMap.trace ℝ B (fderiv ℝ J (w,g)).toLinearMap
    have H := V0808GainGridPairLog.actual C hr.1 hr.2 (pair_disk C k) V₀ θ hθ
      (α,w,g) k₀ (0:B→L[ℝ]ℝ)
    change S v=A-D+(0:B→L[ℝ]ℝ) (J (w,g)) at H
    change S v=A-D
    rw [zero_apply,add_zero] at H
    exact H
  change B₀ k₀ y'-gauss F P k₀ (Y0 r α w g) (slots w g)=pairPaid r S k₀.1 k₀.2
  rw [←hGa,show v=testDirection r k₀ from direction_eq r k₀]
  exact paid_coordinate hr.1.ne' S k₀

/-- Fresh Gaussian anchor transport on the original retained law.
The premise is the fixed-centre bound for exactly this fitted chart score,
and is separately discharged by the actual same-bank postfit theorem. -/
theorem zero_le (C : Data d)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (s p : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Option (Cube C.p)) (u : Icc (0:ℝ) 1) (K : ℝ≥0∞) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    ∀ (θ : X→B≃ᵐB)
      (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) k) α b),
    (∀ α : X,
      (∫⁻ z : B, ENNReal.ofReal
        (∑ b : Option Bool,‖pairPaid r
          (zeroSource (gibbs (scaledPotential C.U C.a)) r
            (pairG₁ C.q k) (pairG₂ C.q C.L k) θ (α,z)) b‖^2)
        ∂((stdGaussian X).prod (stdGaussian X)))≤K) →
    energy C i a Λ ζ k (zeroTime u) θ 0 s x p≤K := by
  intro l r hr θ hθ hFresh
  let j := nodeSlot C i a
  let μ := Λ.condKernel x
  let β := gain p
  let e := full β (localRetained ζ j s 0)
  let law := (sourceRetainedJoint μ (axis β e) β).fst
  let g₁ := pairG₁ C.q k
  let g₂ := pairG₂ C.q C.L k
  let V₀ := pairTimes (zeroTime u) k
  let B₀ := Bsrc C x r g₁ g₂ i.val l j θ
  let P := localP (d:=d) j
  let T := chart C.frame r x i.val l j
  let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L V₀))
  let N := Nrow T P F
  let G := fun y=>ENNReal.ofReal (∑ k₀,(residual μ β e (B₀ k₀) (N k₀) y)^2)
  have h90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score h90 C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode (0:Space d) V₀ (0:V (Option Bool×Fin d))).1
  have hF : ContDiff ℝ 2 F :=
    (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  have hT := (VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s 0).1
  have hN (k₀) : ContDiff ℝ 2 (N k₀) :=
    (rowMap P k₀).contDiff.comp (hF.comp (hT.of_le (by simp)))
  have hB := V0808GainGridBareMotion.source C x hr.1 hr.2 (pair_disk C k) i.val l j V₀ θ hθ
  have hg : Measurable G := (Finset.measurable_sum _ (fun k₀ _=>
     ((VisitCoefficientResidualMotion.smooth μ (VisitCoefficientActiveBudget.physical_gain hp).2.2 e (B₀ k₀) (hB k₀) (N k₀) (hN k₀)).continuous.pow 2).measurable)).ennreal_ofReal
  change (∫⁻ y,G y ∂law)≤_
  rw [V0808GainGridRefreshLaw.local_zero C μ i a ζ hs hp G hg]
  apply le_trans _ (show (∫⁻ _ : ArraySpace (Total C.p C.H+1) d,K ∂law)≤K by simp)
  apply lintegral_mono
  intro y
  let α := center C.frame x i.val l y
  let Γ := (stdGaussian (Space d)).prod (stdGaussian (Space d))
  have hD : Measurable (fun z : Space d×Space d=>double j z.1 z.2 y) := by
    unfold double
    exact (refresh_meas (active j).castSucc).comp
      (((refresh_meas (noise j).castSucc).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  let f := fun z : X×X=>G (double j z.1 z.2 y)
  have hf' : Measurable f := hg.comp hD
  have hProd : (∫⁻ z,f z ∂Γ)=(∫⁻ w,∫⁻ g,G (double j w g y) ∂stdGaussian X ∂stdGaussian X) :=
    lintegral_prod f hf'.aemeasurable
  change (∫⁻ w,∫⁻ g,G (double j w g y) ∂stdGaussian X ∂stdGaussian X)≤K
  rw [←hProd]
  change (∫⁻ z,G (double j z.1 z.2 y) ∂Γ)≤K
  have he (z : Space d×Space d) :
      G (double j z.1 z.2 y)=ENNReal.ofReal
        (∑ b : Option Bool,‖pairPaid r (zeroSource (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (α,z)) b‖^2) := by
    let M := pairPaid r (zeroSource (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (α,z))
    have hRow (i₀ : Option Bool×Fin d) :
        residual μ β e (B₀ i₀) (N i₀) (double j z.1 z.2 y)=M i₀.1 i₀.2 :=
      row C μ x i a ζ hp k u θ hθ z.1 z.2 y i₀
    change ENNReal.ofReal (∑ i₀,(residual μ β e (B₀ i₀) (N i₀) (double j z.1 z.2 y))^2)=
      ENNReal.ofReal (∑ b : Option Bool,‖M b‖^2)
    simp_rw [hRow]
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun b _=>?_
    change (∑ j : Fin d,(M b j)^2)=‖M b‖^2
    exact (EuclideanSpace.real_norm_sq_eq (M b)).symm
  simp_rw [he]
  exact hFresh α
end
end ColdStartV13.V0808GainGridRefreshAnchor
