import ColdStartV13.VisitImpulseConcreteClockCore
import ColdStartV13.ClockLagDifferential
import ColdStartV13.VisitNativeArrayAffineScore
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable


namespace ColdStartV13.VisitImpulseFibreInverse
open MeasureTheory ContinuousLinearMap
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalZeroGainRN
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A single inverse margin controls the actual Jacobian as the
clock and physical inputs vary, without selecting any derivative
of the inverse witness. -/
theorem oneSub (D : E→L[ℝ]E) {k : ℝ} (hD : ‖D‖≤k) (hk : k<1) :
    ∃ A : E≃L[ℝ]E,A.toContinuousLinearMap=1-D ∧
      ‖A.symm.toContinuousLinearMap‖≤(1-k)⁻¹ := by
  have hsmall := hD.trans_lt hk
  let U := isUnit_one_sub_of_norm_lt_one (x:=D) hsmall
  let A := ContinuousLinearEquiv.ofUnit U.unit
  have hA : A.toContinuousLinearMap=1-D := U.unit_spec
  have hP : 0<1-k := sub_pos.mpr hk
  refine ⟨A,hA,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hP.le)
  intro y
  let x := A.symm y
  have he : (1-D) x=y := by rw [←hA]; exact A.apply_symm_apply y
  have hf : x=y+D x := by
    change x-D x=y at he
    exact sub_eq_iff_eq_add.mp he
  have hb : ‖x‖≤‖y‖+k*‖x‖ := by
    calc
      ‖x‖ = ‖y+D x‖ := congrArg norm hf
      _ ≤ ‖y‖+‖D x‖ := norm_add_le _ _
      _ ≤ ‖y‖+k*‖x‖ :=
        add_le_add le_rfl ((D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg x)))
  change ‖x‖≤(1-k)⁻¹*‖y‖
  rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ hP]
  nlinarith only [hb]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] {p : ℕ} {q L r : ℝ}

omit [FiniteDimensional ℝ X] in
/-- The literal Φ⁰ clock obtains both regularity and the positive
quantified inverse directly from the checked scheduled block. -/
theorem native_local (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1) (u : ℝ) {k : ℝ≥0}
    (hLip : LipschitzWith k (correction F hr hr₁ u)) (hk : k<1)
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 2 (F.force t)) (x : X) (z : X×X) :
    let Θ := fun w=>phi0 F hr hr₁ u (x,w)
    ContDiff ℝ 2 Θ ∧ ∃ A : (X×X)≃L[ℝ](X×X), A.toContinuousLinearMap=fderiv ℝ Θ z ∧
      ‖A.symm.toContinuousLinearMap‖≤(1-(k:ℝ))⁻¹ ∧ 0<(fderiv ℝ Θ z).det := by
  intro Θ
  let C := fun w : X×X=>correction F hr hr₁ u (x,w)
  have hC : ContDiff ℝ 2 C := (correction_contDiff F hr hr₁ u hF (by norm_num)).comp
    (contDiff_const.prodMk contDiff_id)
  have hK : LipschitzWith k C := by
    change LipschitzWith k (correction F hr hr₁ u ∘ fun w : X×X=>(x,w))
    simpa using hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  have hd := ((hC.differentiable (by norm_num)) z).hasFDerivAt
  have hJ : fderiv ℝ Θ z=1-fderiv ℝ C z := ((hasFDerivAt_id z).sub hd).fderiv
  obtain ⟨A,hA,hN⟩ := oneSub (fderiv ℝ C z) (hd.le_of_lipschitz hK)
    (show (k:ℝ)<1 by exact_mod_cast hk)
  have hP := (fibreDerivative F hr hr₁ u hLip hk
    (fun t ht ht' => (hF t ht ht').of_le (by norm_num)) x z).2
  exact ⟨contDiff_id.sub hC,A,hA.trans hJ.symm,hN,hP⟩

end
end ColdStartV13.VisitImpulseFibreInverse
#print axioms ColdStartV13.VisitImpulseFibreInverse.native_local


namespace ColdStartV13.VisitImpulseRawClockIBP
open MeasureTheory ContinuousLinearMap Filter Set
open ColdStartV13.ClockWeightedDivergence ColdStartV13.ClockJacobi ColdStartV13.ClockLagDifferential
open scoped ContDiff Topology
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Divergence of the pulled-back genuine velocity on the physical
input block. The Jacobian correction has exactly the sign of the
source Eq.(lag); no differentiated choice of inverse occurs. -/
theorem pull_velocity (Θ W : E→E) (x : E)
    (hΘ : ContDiffAt ℝ 2 Θ x) (hW : DifferentiableAt ℝ W x)
    (A : E≃L[ℝ]E) (hA : fderiv ℝ Θ x=A.toContinuousLinearMap)
    (hpos : 0<(fderiv ℝ Θ x).det) :
    let J := fun z=>Ring.inverse (fderiv ℝ Θ z)
    let V := fun z=>J z (W z)
    let j := fun z=>Real.log (fderiv ℝ Θ z).det
    V x=A.symm (W x) ∧ divergence V x=
      LinearMap.trace ℝ E (A.symm.toContinuousLinearMap.comp (fderiv ℝ W x)).toLinearMap-
        fderiv ℝ j x (V x) := by
  intro J V j
  let D := fderiv ℝ (fderiv ℝ Θ) x
  let e : (E→L[ℝ]E)ˣ := ⟨A,A.symm,by ext; simp,by ext; simp⟩
  have he : (e : E→L[ℝ]E)=fderiv ℝ Θ x := hA.symm
  have hJx : J x=A.symm.toContinuousLinearMap := by
    unfold J
    rw [←he,Ring.inverse_unit]
    rfl
  have hV₀ : V x=A.symm (W x) := by unfold V; rw [hJx]; rfl
  have hDiff : HasFDerivAt (fderiv ℝ Θ) D x :=
    ((hΘ.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hInverse := hasFDerivAt_ringInverse (𝕜:=ℝ) e
  rw [he] at hInverse
  have hJ : HasFDerivAt J _ x := hInverse.comp x hDiff
  have hV : HasFDerivAt V _ x := hJ.clm_apply hW.hasFDerivAt
  have hSym := hΘ.isSymmSndFDerivAt (show minSmoothness ℝ 2≤(2:ℕ∞ω) by simp)
  have hL := logDet_fderiv_apply hDiff A hA hpos (V x)
  have hD : fderiv ℝ V x =
      -(A.symm.toContinuousLinearMap.comp (D (V x)))+
        A.symm.toContinuousLinearMap.comp (fderiv ℝ W x) := by
    rw [hV.fderiv]
    ext b
    simp only [add_apply,neg_apply,comp_apply,flip_apply,hJx,ContinuousLinearMap.mulLeftRight_apply]
    change A.symm (fderiv ℝ W x b)+ -(A.symm ((D b) (A.symm (W x)))) = _
    -- The input direction in the inverse derivative is J(x)W(x).
    have hs : D b (A.symm (W x))=D (A.symm (W x)) b := hSym _ _
    rw [hV₀,hs]
    exact add_comm _ _
  refine ⟨hV₀,?_⟩
  rw [divergence,hD,hL]
  simp only [toLinearMap_add,toLinearMap_neg,map_add,map_neg]
  ring

omit [CompleteSpace E] in
/-- Integral conversion on the identical original input law.
The coefficient S is its weighted skew correction, and the
derivative of the relative log test is never evaluated on a
fabricated independent Gaussian draw. -/
theorem mean_conversion (m : Measure E) [m.IsAddHaarMeasure]
    (U φ : E→ℝ) (hU : Differentiable ℝ U) (V V₀ S : E→E)
    (hV : Differentiable ℝ V) (D : E→ℝ)
    (hZ : Integrable (fun z=>Real.exp (-U z)) m)
    (hU₂ : MemLp (fderiv ℝ U) 2 (law m U)) (hV₂ : MemLp V 2 (law m U))
    (hDv : Integrable (fun z=>‖fderiv ℝ V z‖) (law m U))
    (hDiv : Integrable (divergence V) (law m U))
    (hUV : Integrable (fun z=>fderiv ℝ U z (V z)) (law m U))
    (hA : Integrable (fun z=>fderiv ℝ φ z (V₀ z)) (law m U))
    (hS : Integrable (fun z=>fderiv ℝ φ z (S z)) (law m U))
    (hS₀ : (∫ z,fderiv ℝ φ z (S z) ∂law m U)=0)
    (hD : ∀ᵐ z ∂law m U,D z=fderiv ℝ φ z (V₀ z+S z)+
      fderiv ℝ U z (V z)-divergence V z) :
    (∫ z,D z ∂law m U)=∫ z,fderiv ℝ φ z (V₀ z) ∂law m U := by
  let A := fun z=>fderiv ℝ φ z (V₀ z)
  let B := fun z=>fderiv ℝ φ z (S z)
  let C := fun z=>fderiv ℝ U z (V z)
  have hD' : D =ᵐ[law m U] (A+B+C)-divergence V := hD.mono (fun z hz=>by
    change D z=A z+B z+C z-divergence V z
    simpa only [map_add] using hz)
  have hIA : Integrable A (law m U) := hA
  have hIB : Integrable B (law m U) := hS
  have hIC : Integrable C (law m U) := hUV
  calc
    _ = ∫ z,((A+B+C)-divergence V) z ∂law m U := integral_congr_ae hD'
    _ = (∫ z,(A+B+C) z ∂law m U)-(∫ z,divergence V z ∂law m U) :=
      integral_sub ((hIA.add hIB).add hIC) hDiv
    _ = (∫ z,(A+B) z ∂law m U)+(∫ z,C z ∂law m U)-
          (∫ z,divergence V z ∂law m U) :=
      congrArg (fun a : ℝ=>a-(∫ z,divergence V z ∂law m U))
        (integral_add (hIA.add hIB) hIC)
    _ = (∫ z,A z ∂law m U)+(∫ z,B z ∂law m U)+(∫ z,C z ∂law m U)-
          (∫ z,divergence V z ∂law m U) :=
      congrArg (fun a : ℝ=>a+(∫ z,C z ∂law m U)-(∫ z,divergence V z ∂law m U))
        (integral_add hIA hIB)
    _ = _ := by
      change (∫ z,A z ∂law m U)+(∫ z,fderiv ℝ φ z (S z) ∂law m U)+
        (∫ z,fderiv ℝ U z (V z) ∂law m U)-(∫ z,divergence V z ∂law m U)=_
      rw [hS₀,divergence_weighted_ibp m U V hU hV hZ hU₂ hV₂ hDv]
      ring

end
end ColdStartV13.VisitImpulseRawClockIBP
#print axioms ColdStartV13.VisitImpulseRawClockIBP.pull_velocity
#print axioms ColdStartV13.VisitImpulseRawClockIBP.mean_conversion


namespace ColdStartV13.VisitImpulseLocalClockRate
open MeasureTheory ContinuousLinearMap Filter Set
open ColdStartV13.ClockWeightedDivergence ColdStartV13.ClockJacobi
open ColdStartV13.VisitImpulseNativeClockEnvelope ColdStartV13.VisitImpulseRawClockIBP
open ColdStartV13.LocalZeroGainRN ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulsePhi0Frozen
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open scoped ContDiff Topology
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {p : ℕ} {q L r : ℝ}

local notation "B" => X×X

/-- Exact raw-coordinate fixed-input log-defect derivative before
the actual-law IBP. The test is the *complete* pulled relative
log including the true local log Jacobian. -/
theorem pointwise (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1)
    (x : X) (t : ℝ) (z : B) (U : B→ℝ) (hU : DifferentiableAt ℝ U z)
    (hF : ∀ s : ℝ,0<s→s≤1→ContDiff ℝ 1 (F.force s))
    (A : B≃L[ℝ]B)
    (hΘ : ContDiffAt ℝ 2 (fun y=>phi0 F hr hr₁ t (x,y)) z)
    (hA : fderiv ℝ (fun y=>phi0 F hr hr₁ t (x,y)) z=A.toContinuousLinearMap)
    (hpos : 0<(fderiv ℝ (fun y=>phi0 F hr hr₁ t (x,y)) z).det) :
    let Θ := fun y=>phi0 F hr hr₁ t (x,y)
    let W := fun y=>∑ i,rates p q L r t i • injections F hr hr₁ i x y
    let V := fun y=>Ring.inverse (fderiv ℝ Θ y) (W y)
    let φ := fun y=>referencePotential (Θ y)-U y-Real.log (fderiv ℝ Θ y).det
    HasDerivAt (fun u=>defect F hr hr₁ u (x,z))
      (fderiv ℝ φ z (V z)+fderiv ℝ U z (V z)-divergence V z) t := by
  intro Θ W V φ
  let C := injections F hr hr₁
  have h₁ (j : Cube p) : ContDiff ℝ 1 (fun y : B=>actualForce F hr hr₁ (x,y) j) :=
    (actualForce_contDiff F hr hr₁ hF one_ne_zero j).comp (contDiff_const.prodMk contDiff_id)
  have h₂ (i : Bool×Cube p) : DifferentiableAt ℝ (C i x) z := by
    obtain ⟨b,j⟩ := i
    cases b
    · exact (((h₁ j).prodMk contDiff_const).differentiable one_ne_zero) z
    · exact ((contDiff_const.prodMk (h₁ j)).differentiable one_ne_zero) z
  have hW₀ : HasFDerivAt W (∑ i,rates p q L r t i • fderiv ℝ (C i x) z) z :=
    HasFDerivAt.fun_sum fun i _=>(h₂ i).hasFDerivAt.const_smul (rates p q L r t i)
  have hW : DifferentiableAt ℝ W z := hW₀.differentiableAt
  have hW' : fderiv ℝ W z=∑ i,rates p q L r t i • fderiv ℝ (C i x) z := hW₀.fderiv
  obtain ⟨hTime,hJac⟩ := native_DCT_pair F hr hr₁ x z t hF
  rw [←hW'] at hJac
  obtain ⟨hV,hD⟩ := pull_velocity Θ W z hΘ hW A hA hpos
  change V z=A.symm (W z) at hV
  change divergence V z=
    LinearMap.trace ℝ B (A.symm.toContinuousLinearMap.comp (fderiv ℝ W z)).toLinearMap-
      fderiv ℝ (fun y=>Real.log (fderiv ℝ Θ y).det) z (V z) at hD
  have hJ : DifferentiableAt ℝ (fun y=>Real.log (fderiv ℝ Θ y).det) z :=
    ((det_differentiable (E:=B) (fderiv ℝ Θ z)).comp z
      ((hΘ.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiableAt one_ne_zero)).log hpos.ne'
  have hP := (refPotential_derivative (Θ z)).comp z
    (hΘ.differentiableAt (by norm_num : (2:ℕ∞ω)≠0)).hasFDerivAt
  have hφ : fderiv ℝ φ z =
      (referenceCovector (Θ z)).comp (fderiv ℝ Θ z)-fderiv ℝ U z-
        fderiv ℝ (fun y=>Real.log (fderiv ℝ Θ y).det) z :=
    ((hP.sub hU.hasFDerivAt).sub hJ.hasFDerivAt).fderiv
  have hId : fderiv ℝ Θ z (V z)=W z := by
    rw [hA,hV]
    exact A.apply_symm_apply _
  have hVal := local_rate F hr hr₁ x z (W z) (fderiv ℝ W z) A hTime hJac hA hpos
  have hFi : (fun u=>defect F hr hr₁ u (x,z))=
      fun u=>Real.log (referenceDensity z)-Real.log (referenceDensity (phi0 F hr hr₁ u (x,z)))-
        Real.log (fderiv ℝ (fun y=>phi0 F hr hr₁ u (x,y)) z).det := by
    funext u
    exact congrArg (fun D : B→L[ℝ]B=>Real.log (referenceDensity z)-
      Real.log (referenceDensity (phi0 F hr hr₁ u (x,z)))-Real.log D.det)
      (jac_slice F hr hr₁ u
        ((contDiff_snd.sub (correction_contDiff F hr hr₁ u hF one_ne_zero)).differentiable one_ne_zero) x z)
  rw [hFi]
  convert hVal using 1
  rw [hφ,hD]
  simp only [sub_apply,comp_apply,hId]
  ring

end
end ColdStartV13.VisitImpulseLocalClockRate
#print axioms ColdStartV13.VisitImpulseLocalClockRate.pointwise


namespace ColdStartV13.VisitImpulseArrayClockPair
open ContinuousLinearMap
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalZeroGainLag ColdStartV13.LocalZeroGainRN
open ColdStartV13.ClockLagDifferential ColdStartV13.ClockJacobi
open scoped NNReal ContDiff
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {p : ℕ} {q L r : ℝ}
local notation "B" => X×X

/-- Exact Eq.(lag) direction after subtracting the true skew.
The tested pulled log-ratio derivative is precisely the original
p_A + ĥ_A applied to the residual velocity, not a score of an
independent block. Here dU identifies the actual raw log density. -/
theorem tested (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1) (u : ℝ) {k : ℝ≥0}
    (hLip : LipschitzWith k (correction F hr hr₁ u)) (hk : k<1)
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 2 (F.force t))
    (x : X) (z δ : B) (pA : B→L[ℝ]ℝ)
    (U : B→ℝ) (hU : HasFDerivAt U (referenceCovector z-pA) z)
    (A : B≃L[ℝ]B)
    (hA : fderiv ℝ (fun w=>phi0 F hr hr₁ u (x,w)) z=A.toContinuousLinearMap)
    (hpos : 0<(fderiv ℝ (fun w=>phi0 F hr hr₁ u (x,w)) z).det) :
    let Θ := fun w=>phi0 F hr hr₁ u (x,w)
    let N := fun w=>Ring.inverse (fderiv ℝ Θ w)-1
    let φ := fun w=>referencePotential (Θ w)-U w-Real.log (fderiv ℝ Θ w).det
    let hA := referenceCovector (Θ z) δ-referenceCovector z δ-
      weightedAdjointPair (referenceCovector z) pA N z δ
    fderiv ℝ φ z (A.symm δ)=pA δ+hA := by
  intro Θ N φ hLagA
  let j := fun y=>Real.log (referenceDensity y)-Real.log (referenceDensity (Θ y))-
    Real.log (fderiv ℝ Θ y).det
  have hJ := phi0_exact_lag F hr hr₁ u hLip hk hF x z (A.symm δ) pA
  have hrw : fderiv ℝ Θ z (A.symm δ)=δ := by
    rw [hA]
    exact A.apply_symm_apply _
  change fderiv ℝ j z (A.symm δ)=
      referenceCovector (Θ z) (fderiv ℝ Θ z (A.symm δ))-
      referenceCovector z (fderiv ℝ Θ z (A.symm δ))-
      weightedAdjointPair (referenceCovector z) pA N z (fderiv ℝ Θ z (A.symm δ))+
      pA (fderiv ℝ Θ z (A.symm δ)-A.symm δ) at hJ
  rw [hrw] at hJ
  change fderiv ℝ j z (A.symm δ)=hLagA+pA (δ-A.symm δ) at hJ
  have hΘ : ContDiff ℝ 2 Θ :=
    (contDiff_snd.sub (correction_contDiff F hr hr₁ u hF (by norm_num))).comp
      (contDiff_const.prodMk contDiff_id)
  have hDf : DifferentiableAt ℝ (fderiv ℝ Θ) z :=
    (hΘ.contDiffAt.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiableAt one_ne_zero
  have hdet : DifferentiableAt ℝ (fun y=>Real.log (fderiv ℝ Θ y).det) z := by
    change DifferentiableAt ℝ (Real.log ∘ (fun A : B→L[ℝ]B=>A.det) ∘ fderiv ℝ Θ) z
    exact (Real.differentiableAt_log hpos.ne').comp z ((det_differentiable (fderiv ℝ Θ z)).comp z hDf)
  have hs := (refPotential_derivative (Θ z)).comp z (hΘ.differentiable (by norm_num) z).hasFDerivAt
  have hj : DifferentiableAt ℝ j z := by
    have he : j=fun y=>referencePotential (Θ y)-referencePotential y-Real.log (fderiv ℝ Θ y).det := by
      funext y
      simp only [j,logReferenceDensity_eq]
      ring
    rw [he]
    exact (hs.differentiableAt.sub (refPotential_derivative z).differentiableAt).sub hdet
  have hφ : φ=j+referencePotential-U := by
    funext y
    simp only [Pi.add_apply,Pi.sub_apply,φ,j,logReferenceDensity_eq]
    ring
  rw [hφ,fderiv_sub (hj.add (refPotential_derivative z).differentiableAt) hU.differentiableAt,
    fderiv_add hj (refPotential_derivative z).differentiableAt, hU.fderiv,
    (refPotential_derivative z).fderiv]
  simp only [add_apply,sub_apply,hJ,map_sub,hLagA]
  ring

end
end ColdStartV13.VisitImpulseArrayClockPair
#print axioms ColdStartV13.VisitImpulseArrayClockPair.tested


namespace ColdStartV13.VisitImpulseLocalRawArrayScore
open MeasureTheory InnerProductSpace ContinuousLinearMap WithLp
open ColdStartV13.VisitNativeArrayAffineScore ColdStartV13.VisitNativeSpareReadSplit
open ColdStartV13.VisitNativeArrayBilinear ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitActualAngularMixed
open ColdStartV13.VisitSpareTranslation ColdStartV13.FisherHeatPointwise
open ColdStartV13.LocalZeroGainLag ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitAmbientGainPDE
open scoped RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "B" => X×X
local notation "B₂" => WithLp 2 B

/-- Genuine relative p_A on the frozen physical two-slot fibre.
The complement is fixed at its actual read, and subtracting a
conditional mass constant does not change this covector. -/
theorem array_fibre (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀w,0<k w)
    (c : Fin n→ℝ) (Q : B₂→L[ℝ]A) (x : X) (base : A) (a : B)
    (hRead : Q.adjoint (base+Q (WithLp.toLp 2 a))=WithLp.toLp 2 a)
    (ℓ : ℝ) :
    let T := fun o : B=>(x,base+Q (WithLp.toLp 2 o))
    let U := fun o : B=> -Real.log (raw k c (T o))+ℓ
    let V := Q.adjoint (lift c (momentum k c (T a)))
    let pA := (innerSL ℝ V).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap
    HasFDerivAt U (referenceCovector a-pA) a := by
  intro T U V pA
  let H := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap
  let S : B→L[ℝ](State d n) := (0 : B→L[ℝ]X).prod (Q.comp H)
  have hT : HasFDerivAt T S a := by
    have he : (fun o : B=>(x,base)+S o)=T := by
      funext o
      apply Prod.ext
      · change x+0=x
        exact add_zero _
      · rfl
    rw [←he]
    exact S.hasFDerivAt.const_add _
  have hK := raw_jets k hk hpos c
  let f := Real.log ∘ raw k c
  have hf : Differentiable ℝ f :=
    (hK.1.log (fun z=>(hK.2 z).ne')).differentiable (by norm_num)
  have hg := (raw_array k hk hpos c (T a))
  refine ((((hf (T a)).hasFDerivAt.comp a hT).neg).add_const ℓ).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change -(fderiv ℝ f (T a)) (0,Q (H v)) = referenceCovector a v-pA v
  have hRead' : Q.adjoint (T a).2=WithLp.toLp 2 a := hRead
  rw [←array_covector,hg,inner_sub_left,←Q.adjoint_inner_left,←Q.adjoint_inner_left,hRead']
  have hRef : referenceCovector a v = inner ℝ (WithLp.toLp 2 a) (H v) := by
    simp only [referenceCovector,add_apply,comp_apply,innerSL_apply_apply,WithLp.prod_inner_apply]
    rfl
  rw [hRef]
  change -(inner ℝ V (H v)-inner ℝ (WithLp.toLp 2 a) (H v)) =
      inner ℝ (WithLp.toLp 2 a) (H v)-inner ℝ V (H v)
  ring

end
end ColdStartV13.VisitImpulseLocalRawArrayScore
#print axioms ColdStartV13.VisitImpulseLocalRawArrayScore.array_fibre


namespace ColdStartV13.VisitImpulseClockMeasurable
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact selected clock derivative is jointly measurable on the
real active time interval. No measurable selection of inverse
Jacobians or conditional entropy derivatives is assumed. -/
theorem joint (j : ℝ×Ω→ℝ) (hj : Measurable j) (I : Set ℝ) (hI : MeasurableSet I)
    (w : ℝ×Ω→ℝ)
    (hd : ∀ t∈I,∀ z,HasDerivAt (fun s=>j (s,z)) (w (t,z)) t) :
    Measurable ((Prod.fst ⁻¹' I).indicator w) := by
  let S : Set (ℝ×Ω) := Prod.fst ⁻¹' I
  let f := fun (h : ℝ) (p : ℝ×Ω)=>h⁻¹ • (j (p.1+h,p.2)-j p)
  have hf (h : ℝ) : Measurable (f h) := by
    let g := fun p : ℝ×Ω=>j (p.1+h,p.2)
    have hg : Measurable g := hj.comp ((measurable_fst.add_const h).prodMk measurable_snd)
    change Measurable (fun p : ℝ×Ω=>(h⁻¹ : ℝ)*(g p-j p))
    exact (hg.sub hj).const_mul _
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ))
    (f:=fun h=>S.indicator (f h)) (fun h=>(hf h).indicator (measurable_fst hI)) ?_
  refine tendsto_pi_nhds.2 ?_
  rintro ⟨t,z⟩
  change Tendsto (fun h=>S.indicator (f h) (t,z)) (𝓝[≠] (0:ℝ)) (𝓝 (S.indicator w (t,z)))
  by_cases ht : t∈I
  · have htz : (t,z)∈S := ht
    simpa only [Set.indicator_of_mem htz,f] using (hd t ht z).tendsto_slope_zero
  · have htz : (t,z)∉S := ht
    simpa only [Set.indicator_of_notMem htz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(0:ℝ)) (𝓝[≠] (0:ℝ)) (𝓝 0))

/-- DCT on the identical raw-tape law, with its already verified
quadratic envelope. The selected derivative is genuine and the
finite input measure is never changed during differentiation. -/
theorem local_mean (P : Measure Ω) (j w : ℝ×Ω→ℝ) (hj : Measurable j)
    (I : Set ℝ) (hI : MeasurableSet I) {t : ℝ} (hit : I∈𝓝 t) (hti : t∈I)
    (hd : ∀ s∈I,∀ z,HasDerivAt (fun u=>j (u,z)) (w (s,z)) s)
    (D : Ω→ℝ) (hD : Integrable D P)
    (hB : ∀ᵐ z ∂P,∀ s∈I,‖w (s,z)‖≤D z)
    (hJ : Integrable (fun z=>j (t,z)) P) :
    HasDerivAt (fun s=>∫ z,j (s,z) ∂P) (∫ z,w (t,z) ∂P) t := by
  have hm := joint j hj I hI w hd
  have hmt : Measurable (fun z=>w (t,z)) := by
    have ht : Measurable (fun z : Ω=>(t,z)) := measurable_const.prodMk measurable_id
    have h := hm.comp ht
    change Measurable (fun z=>((Prod.fst ⁻¹' I).indicator w) (t,z)) at h
    have he : (fun z : Ω=>((Prod.fst ⁻¹' I).indicator w) (t,z))=fun z=>w (t,z) := by
      funext z
      exact Set.indicator_of_mem (show (t,z)∈(Prod.fst ⁻¹' I) from hti) _
    exact he ▸ h
  have hj' (t : ℝ) : Measurable (fun z : Ω=>j (t,z)) :=
    hj.comp (measurable_const.prodMk measurable_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun s z=>j (s,z))
    (F':=fun s z=>w (s,z)) hit (Eventually.of_forall fun t=>(hj' t).aestronglyMeasurable)
    hJ hmt.aestronglyMeasurable hB hD (ae_of_all _ fun z t ht=>hd t ht z)).2

end
end ColdStartV13.VisitImpulseClockMeasurable
#print axioms ColdStartV13.VisitImpulseClockMeasurable.joint
#print axioms ColdStartV13.VisitImpulseClockMeasurable.local_mean


namespace ColdStartV13.VisitImpulseClockWeightedSkew
open MeasureTheory ContinuousLinearMap Finset Filter
open ColdStartV13.ClockWeightedDivergence ColdStartV13.VisitImpulseSkewCoordinates
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]

def velocity (e : I→E) (U : E→ℝ) (K : I→I→E→ℝ) (x : E) : E :=
  ∑ i,∑ j,(fderiv ℝ U x (e j)*K i j x-fderiv ℝ (K i j) x (e j)) • e i

/-- The cutoff cancellation is on the same normalized law and its
own adjoint velocity, including the raw momentum-score contribution.
Only first-order products are integrability hypotheses. -/
theorem cancels (m : Measure E) [m.IsAddHaarMeasure] (e : I→E)
    (U φ : E→ℝ) (K : I→I→E→ℝ)
    (hU : ContDiff ℝ 1 U) (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ i j,ContDiff ℝ 1 (K i j)) (hanti : ∀ i j x,K i j x= -K j i x)
    (hZ : Integrable (fun z=>Real.exp (-U z)) m)
    (hI : Integrable (fun z=>fderiv ℝ φ z (velocity e U K z)) (law m U))
    (hM : ∀ i j,Integrable (fun z=>fderiv ℝ φ z (e i)*K i j z) (law m U)) :
    (∫ z,fderiv ℝ φ z (velocity e U K z) ∂law m U)=0 := by
  let a := fun z=>Real.exp (-U z)
  have ha : ContDiff ℝ 1 a := hU.neg.exp
  have hDa (z : E) : HasFDerivAt a (-(a z) • fderiv ℝ U z) z := by
    simpa only [a,Pi.neg_apply,smul_neg,neg_smul] using
      (((hU.differentiable one_ne_zero) z).hasFDerivAt.neg.exp)
  have hDK (i j : I) (z : E) :
      fderiv ℝ (fun z=>a z*K i j z) z (e j) =
        a z*(fderiv ℝ (K i j) z (e j)-fderiv ℝ U z (e j)*K i j z) := by
    change fderiv ℝ (a*K i j) z (e j)=_
    rw [((hDa z).mul ((hK i j).differentiable one_ne_zero z).hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  let q := fun z=>fderiv ℝ φ z (velocity e U K z)
  have hEq : (fun z=>∑ i,∑ j,-(fderiv ℝ φ z (e i)*
      fderiv ℝ (fun z=>a z*K i j z) z (e j)))=fun z=>a z*q z := by
    funext z
    simp only [hDK,q,velocity,map_sum,map_smul,smul_eq_mul,mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hIa : Integrable (fun z=>a z*q z) m := (integrable_tilted_iff hZ _).mp hI
  have hMa (i j : I) : Integrable (fun z=>fderiv ℝ φ z (e i)*(a z*K i j z)) m := by
    refine ((integrable_tilted_iff hZ _).mp (hM i j)).congr (ae_of_all _ fun z=>?_ )
    dsimp only [a]
    ring
  have h0 := noncompact m e a φ K ha hφ hK hanti (hEq.symm ▸ hIa) hMa
  change (∫ z,q z ∂law m U)=0
  have hN : (∫ z,q z ∂law m U)=(∫ z,a z*q z ∂m)/(∫ z,a z ∂m) := by
    rw [law,integral_tilted,←integral_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun z=>?_
    change a z / (∫ y,a y ∂m) * q z = a z*q z/(∫ y,a y ∂m)
    ring
  rw [hEq] at h0
  rw [hN,h0,zero_div]

end
end ColdStartV13.VisitImpulseClockWeightedSkew
#print axioms ColdStartV13.VisitImpulseClockWeightedSkew.cancels

