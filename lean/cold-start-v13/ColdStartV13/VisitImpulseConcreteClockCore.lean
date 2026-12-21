import ColdStartV13.VisitImpulseEntropyFollow
import ColdStartV13.LocalZeroGainRN
import ColdStartV13.InitialBlockCoordinates
import ColdStartV13.VisitComplementDensity
import ColdStartV13.QuadratureReconstruct
import ColdStartV13.VisitRootMomentumInverse
import ColdStartV13.VisitImpulseEntropyClockCore
import ColdStartV13.VisitNativeDensityIBP
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ColdStartV13.VisitTerminalRetainedTail
import ColdStartV13.Precision
import ColdStartV13.VisitTameChartDensity
import ColdStartV13.VisitImpulseEntropyNativeCore
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

namespace ColdStartV13.VisitImpulsePhysicalFibreDefect
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitImpulseFibreRN
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN
open scoped ENNReal NNReal ContDiff ProbabilityTheory
noncomputable section

variable {Ω X : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {p : ℕ} {q L r : ℝ}

def jac (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (z : X×(X×X)) :=
  (fderiv ℝ (phi0 F hr hr1 u) z).comp (ContinuousLinearMap.inr ℝ X (X×X))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem jac_slice (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ)
    (hθ : Differentiable ℝ (phi0 F hr hr1 u)) (x : X) (w : X×X) :
    jac F hr hr1 u (x,w)=fderiv ℝ (fun z=>phi0 F hr hr1 u (x,z)) w := by
  let J := ContinuousLinearMap.inr ℝ X (X×X)
  have hJ : HasFDerivAt (fun z : X×X=>(x,z)) J w := by
    simpa [J] using (ContinuousLinearMap.inr ℝ X (X×X)).hasFDerivAt.const_add (x,0)
  exact ((hθ (x,w)).hasFDerivAt.comp w hJ).fderiv.symm

def defect (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (z : X×(X×X)) :=
  Real.log (referenceDensity z.2)-Real.log (referenceDensity (phi0 F hr hr1 u z))-
    Real.log (jac F hr hr1 u z).det

theorem defect_measurable (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ)
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 1 (F.force t)) :
    Measurable (defect F hr hr1 u) := by
  have hθ : ContDiff ℝ 1 (phi0 F hr hr1 u) :=
    contDiff_snd.sub (correction_contDiff F hr hr1 u hF one_ne_zero)
  have hRef : Continuous (referenceDensity (E:=X)) := by
    unfold referenceDensity EntropyJacobian.normalizedDensity
    have h : Continuous (ExactLMCMixing.quadratic (E:=X) 1) := by unfold ExactLMCMixing.quadratic;fun_prop
    exact ((h.neg.rexp.div_const _).comp continuous_fst).mul ((h.neg.rexp.div_const _).comp continuous_snd)
  have hJac : Continuous (jac F hr hr1 u) :=
    (hθ.continuous_fderiv (by norm_num)).clm_comp continuous_const
  exact ((hRef.measurable.comp measurable_snd).log.sub
    (hRef.measurable.comp hθ.continuous.measurable).log).sub
      ((ContinuousLinearMap.continuous_det.comp hJac).measurable.log)

/-- One original terminal Φ⁰ layer acting at its physical side-dependent
centre. Exact conditional reference defect, with no independent copy of
the force table and no artificial Gaussian replacement under the actual law. -/
theorem local_actual
    (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ)
    {k : NNReal} (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 1 (F.force t))
    (ν0 : Measure Ω) [IsProbabilityMeasure ν0]
    (x : Ω→X) (hx : Measurable x) (T : Ω×(X×X)≃ᵐΩ×(X×X))
    (hT : ∀ z,T z=(z.1,phi0 F hr hr1 u (x z.1,z.2))) :
    let R := ν0.prod (reference X)
    R.map T≪R ∧ (fun z=>llr (R.map T) R (T z)) =ᵐ[R]
       fun z=>defect F hr hr1 u (x z.1,z.2) := by
  intro R
  let κ := Kernel.const Ω (reference X)
  let : IsProbabilityMeasure (reference X) :=
    inferInstanceAs (IsProbabilityMeasure ((stdGaussian X).prod (stdGaussian X)))
  let : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (Kernel.const Ω (reference X)))
  have hR : ν0 ⊗ₘ κ=R := Measure.compProd_const
  have hθ : Differentiable ℝ (phi0 F hr hr1 u) :=
    (contDiff_snd.sub (correction_contDiff F hr hr1 u hF one_ne_zero)).differentiable one_ne_zero
  have hFix (z : Ω×(X×X)) : (T z).1=z.1 := by
    have h := congrArg (fun w : Ω×(X×X)=>w.1) (hT z)
    exact h
  let j := fun z : Ω×(X×X)=>defect F hr hr1 u (x z.1,z.2)
  have hj : Measurable j := (defect_measurable F hr hr1 u hF).comp
    ((hx.comp measurable_fst).prodMk measurable_snd)
  have hA (y : Ω) : (κ y).map (fun a=>(T (y,a)).2)≪κ y := by
    have f : (fun a=>(T (y,a)).2)=fun a=>phi0 F hr hr1 u (x y,a) :=
      funext (fun a=>congrArg Prod.snd (hT (y,a)))
    rw [f]
    simp only [κ,Kernel.const_apply]
    exact (phi0_source_RN F hr hr1 u hLip hk hF (x y)).1
  have hJ (y : Ω) : (fun a=>llr ((κ y).map (fun b=>(T (y,b)).2)) (κ y) ((T (y,a)).2)) =ᵐ[κ y]
      fun a=>j (y,a) := by
    have hF' := (phi0_source_RN F hr hr1 u hLip hk hF (x y)).2
    have he : (fun a=>Real.log (referenceDensity a)-Real.log (referenceDensity (phi0 F hr hr1 u (x y,a)))-
        Real.log (fderiv ℝ (fun z=>phi0 F hr hr1 u (x y,z)) a).det)=(fun a=>j (y,a)) := by
      funext a
      dsimp only [j,defect]
      rw [jac_slice F hr hr1 u hθ (x y) a]
    rw [he] at hF'
    simpa only [κ,Kernel.const_apply,hT] using hF'
  have h := lift ν0 κ κ T hFix j hj (ae_of_all _ hA) (ae_of_all _ hJ)
  rw [hR] at h
  exact h

end
end ColdStartV13.VisitImpulsePhysicalFibreDefect

#print axioms ColdStartV13.VisitImpulsePhysicalFibreDefect.local_actual


namespace ColdStartV13.VisitImpulseInitialBlockRN
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.ComparisonTableTree ColdStartV13.InitialBlockCoordinates
open ColdStartV13.LocalZeroGainRN ColdStartV13.VisitComplementDensity
open scoped ENNReal NNReal
noncomputable section

open private det_positive from ColdStartV13.LocalZeroGainRN

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {p : ℕ} {q L : ℝ}

def defect (F : Frame p q L X) (x z : X) :=
  Real.log (stdDensity z)-Real.log (stdDensity (initialBlock F (x,z)))-
    Real.log (fderiv ℝ (fun b : X=>initialBlock F (x,b)) z).det

/-- The initial Gaussian reference defect before the Y-shear.
The physical B_c fibre is the original Fejér fitted block. Its
orientation comes from the same near-identity bound as its inverse. -/
theorem initial_reference (F : Frame p q L X) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹<1)
    (hF : ∀ v : ℝ, 0 < v → v ≤ 1 → ContDiff ℝ 1 (F.force v)) (x : X) :
    let Q := stdGaussian X
    let θ := fun z : X=>initialBlock F (x,z)
    Q.map θ≪Q ∧ (fun z=>MeasureTheory.llr (Q.map θ) Q (θ z)) =ᵐ[Q] defect F x := by
  intro Q θ
  let C := fun z : X=>rootCorrection F (x,z)
  let T := (initialBlockFibreHomeomorph F hp hsmall x).toMeasurableEquiv
  have hT₀ : (T : X→X)=θ := funext (initialBlockFibreHomeomorph_apply F hp hsmall x)
  have hC : ContDiff ℝ 1 C := (rootCorrection_contDiff F hF one_ne_zero).comp
    (contDiff_const.prodMk contDiff_id)
  have hθ : ContDiff ℝ 1 θ := contDiff_id.sub hC
  have hL : LipschitzWith (F.lip*(1-F.lip*F.rootBound)⁻¹) C :=
    ((rootCorrection_lipschitz F hp).comp ((LipschitzWith.const x).prodMk LipschitzWith.id)).weaken (by simp)
  have hT (z : X) : HasFDerivAt T (fderiv ℝ θ z) z := by
    rw [hT₀]
    exact ((hθ.differentiable one_ne_zero) z).hasFDerivAt
  have hJ : Measurable (fun z=>(fderiv ℝ θ z).det) :=
    (ContinuousLinearMap.continuous_det.comp (hθ.continuous_fderiv (by norm_num))).measurable
  have hP (z : X) : 0<(fderiv ℝ θ z).det := by
    have hh := ((hC.differentiable one_ne_zero) z).hasFDerivAt
    have hD : HasFDerivAt θ (1-fderiv ℝ C z) z := (hasFDerivAt_id z).sub hh
    have hN := (hh.le_of_lipschitz hL).trans_lt (by exact_mod_cast hsmall)
    rw [hD.fderiv]
    exact det_positive _ hN
  have hg := (stdDensity_contDiff (E:=X)).continuous.measurable
  have hQ : Q = (volume : Measure X).withDensity (fun z=>ENNReal.ofReal (stdDensity z)) :=
    stdGaussian_eq_densityLaw
  have hMass : (∫⁻ z,ENNReal.ofReal (stdDensity z) ∂(volume : Measure X))=1 := by
    have h : Q Set.univ=1 := measure_univ
    rw [hQ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact h
  have hgI : Integrable (stdDensity (E:=X)) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
      (ae_of_all _ fun z=>(stdDensity_pos z).le)).mp (hMass.symm ▸ ENNReal.one_ne_top)
  have h := exact_sameReference_RN volume hg hgI (fun _=>stdDensity_pos _) T hT hJ hP Q hQ
  have hD : defect F x = (fun y=>Real.log (stdDensity y)-Real.log (stdDensity (θ y))-
      Real.log (fderiv ℝ θ y).det) := rfl
  rw [hD]
  simpa only [hT₀] using h

end
end ColdStartV13.VisitImpulseInitialBlockRN

#print axioms ColdStartV13.VisitImpulseInitialBlockRN.initial_reference


namespace ColdStartV13.VisitImpulseLocalClockWeights
open Set Real Finset MeasureTheory
open ColdStartV13.VisitCoefficients ColdStartV13.QuadratureTail ColdStartV13.VisitGrid
open ColdStartV13.LocalZeroGainBlock
open scoped Topology
noncomputable section

def valueRate (n : ℕ) (u : ℝ) := readRow n (fun j=>modeSlope j u)

theorem value_deriv (n : ℕ) (u : ℝ) (j : Index n) :
    HasDerivAt (fun t=>value n t j) (valueRate n u j) u := by
  unfold value valueRate readRow datumWeight
  apply HasDerivAt.fun_sum
  intro k _
  exact (mode_hasDerivAt k u).mul_const _

theorem unit_deriv (n : ℕ) (u : ℝ) (j : Index n) :
    HasDerivAt (fun t=>integ n (fun _=>1) t j) (value n u j) u := by
  unfold integ value readRow datumWeight
  apply HasDerivAt.fun_sum
  intro k _
  have hc : Continuous (mode k) :=
    (show Differentiable ℝ (mode k) from fun t=>(mode_hasDerivAt k t).differentiableAt).continuous
  have hk := intervalIntegral.integral_hasDerivAt_right (a:=0)
    (hc.intervalIntegrable (0:ℝ) u) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply HasDerivAt.mul_const
  simpa only [moments,one_mul] using hk

def Wrate (p : ℕ) (q L r u : ℝ) (j : Cube p) : ℝ :=
  r*tensor p (valueRate ((2^p:ℕ)^2) u)
    (integ (2^p) (gradeWeight p (q^2)) 1) (value (2^p) (1/2)) j -
  ((1/2)/((q^2)^2/L)) *
    tensor p (value ((2^p:ℕ)^2) u) (integ (2^p) (gradeWeight p (q^2)) 1) (slopeMid (2^p)) j

def Grate (p : ℕ) (u : ℝ) (j : Cube p) : ℝ :=
  (1/2:ℝ) * (tensor p (value ((2^p:ℕ)^2) u) (value (2^p) 0) (value (2^p) (1/2)) j -
    tensor p (value ((2^p:ℕ)^2) u) (value (2^p) 1) (value (2^p) (1/2)) j)

theorem Wderiv (p : ℕ) (q L r u : ℝ) (j : Cube p) :
    HasDerivAt (fun t=>zeroRowW p q L r t j) (Wrate p q L r u j) u := by
  let m := (2^p:ℕ)
  let a := (integ m (gradeWeight p (q^2)) 1) j.2.1
  let b := (value m (1/2)) j.2.2
  let c := (slopeMid m) j.2.2
  let d := dRow p (q^2) 0 1 (1/2) j
  have h₁ := (((value_deriv (m^2) u j.1).mul_const a).mul_const b).sub_const d
  have h₂ := ((unit_deriv (m^2) u j.1).mul_const a).mul_const c
  have h := (h₁.const_mul r).sub (h₂.const_mul ((1/2)/((q^2)^2/L)))
  exact h

theorem Gderiv (p : ℕ) (u : ℝ) (j : Cube p) :
    HasDerivAt (fun t=>zeroRowG p t j) (Grate p u j) u := by
  let m := (2^p:ℕ)
  let a := (value m 0) j.2.1
  let b := (value m 1) j.2.1
  let c := (value m (1/2)) j.2.2
  have h₁ := ((unit_deriv (m^2) u j.1).mul_const a).mul_const c
  have h₂ := ((unit_deriv (m^2) u j.1).mul_const b).mul_const c
  exact (h₁.sub h₂).const_mul (1/2:ℝ)

theorem valueRate_cont (n : ℕ) (j : Index n) : Continuous (fun u=>valueRate n u j) := by
  unfold valueRate readRow datumWeight
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul_const
  unfold modeSlope
  exact ((Polynomial.continuous _).comp (continuous_const.sub (continuous_id.const_mul 2))).const_mul (-2)

theorem continuous_value_at (n : ℕ) (i : Index n) : Continuous (fun u=>value n u i) :=
  (show Differentiable ℝ (fun u=>value n u i) from fun u=>(value_deriv n u i).differentiableAt).continuous

theorem continuous_Wrate (p : ℕ) (q L r : ℝ) (j : Cube p) : Continuous (fun t=>Wrate p q L r t j) := by
  unfold Wrate tensor
  apply Continuous.sub
  · exact (((valueRate_cont _ _).mul_const _).mul_const _).const_mul _
  · exact (((continuous_value_at _ _).mul_const _).mul_const _).const_mul _

theorem continuous_Grate (p : ℕ) (j : Cube p) : Continuous (fun t=>Grate p t j) := by
  unfold Grate tensor
  exact ((((continuous_value_at _ _).mul_const _).mul_const _).sub
    (((continuous_value_at _ _).mul_const _).mul_const _)).const_mul _

/-- The correct local coefficients and their derivatives have one
finite, state-independent bound on the full compact clock. This is
a qualitative integration constant, not a rate or a new fit estimate. -/
theorem compact_bound (p : ℕ) (q L r : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ u∈Icc (0:ℝ) 1,
      (∑ j : Cube p, (|zeroRowW p q L r u j|+|zeroRowG p u j|+|Wrate p q L r u j|+|Grate p u j|))≤C := by
  let f := fun u=>∑ j : Cube p, (|zeroRowW p q L r u j|+|zeroRowG p u j|+|Wrate p q L r u j|+|Grate p u j|)
  have hf : Continuous f := by
    dsimp only [f]
    apply continuous_finsetSum
    intro j _
    have hW : Differentiable ℝ (fun t=>zeroRowW p q L r t j) :=
      fun t=>(Wderiv p q L r t j).differentiableAt
    have hG : Differentiable ℝ (fun t=>zeroRowG p t j) :=
      fun t=>(Gderiv p t j).differentiableAt
    exact ((hW.continuous.abs.add hG.continuous.abs).add
      (continuous_Wrate p q L r j).abs).add (continuous_Grate p j).abs
  obtain ⟨u,hu,hMax⟩ := isCompact_Icc.exists_isMaxOn 
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hf.continuousOn
  exact ⟨f u,Finset.sum_nonneg (fun _ _=>by positivity),fun t ht=>Filter.eventually_principal.mp hMax t ht⟩

end
end ColdStartV13.VisitImpulseLocalClockWeights

#print axioms ColdStartV13.VisitImpulseLocalClockWeights.Wderiv
#print axioms ColdStartV13.VisitImpulseLocalClockWeights.Gderiv
#print axioms ColdStartV13.VisitImpulseLocalClockWeights.compact_bound


namespace ColdStartV13.VisitImpulseInitialRead
open Finset MeasureTheory
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.InitialBlockCoordinates
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit
noncomputable section

/-- On the actual input terminal row, the primitive rule is exactly
the Fejér weight, not merely an approximation of it. -/
theorem primitive_one (p : ℕ) (hp : 1≤p) (j : Clock p) :
    primitiveWeight p hp 1 j=(1/2:ℝ)*fejer (gridN p) j := by
  classical
  let i : Grid (gridN p) := ⟨j.val, by rw [order_gridN p hp];exact j.isLt⟩
  have hM : 2≤(2:ℕ)^p := by simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) hp
  change (1/2:ℝ)*(∫ x in (0:ℝ)..1,(weightedFit (gridN p) (2^p) (Pi.single (M:=fun _ : Grid (gridN p) => ℝ) i 1)).eval x)=_
  rw [weightedFit_integral_mean (Pi.single (M:=fun _ : Grid (gridN p) => ℝ) i 1) hM (order_gridN p hp)]
  congr 1
  calc
    _ = fejer (gridN p) i * Pi.single (M:=fun _ : Grid (gridN p) => ℝ) i 1 i := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        simp [hki]
      · simp
    _ = _ := by simp [i]

/-- The root coordinate of the actual terminal Ξ chart is the
B_c used in its conditional Gaussian RN defect. -/
theorem actual_Bc {p : ℕ} {q L : ℝ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (F : Frame p q L X)
    (hp : 1≤p) (x z : X) :
    z-∑ j,primitiveWeight p hp 1 j • F.force (rootRadius p j) (F.rootSolve x z j)
       =initialBlock F (x,z) := by
  simp only [primitive_one,initialBlock,rootCorrection,Finset.smul_sum,smul_smul]

end
end ColdStartV13.VisitImpulseInitialRead

#print axioms ColdStartV13.VisitImpulseInitialRead.actual_Bc


namespace ColdStartV13.VisitImpulsePhi0Frozen
open MeasureTheory Set Finset InnerProductSpace ContinuousLinearMap
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitImpulseNativeClockEnvelope
open ColdStartV13.VisitImpulseLocalClockWeights
open scoped NNReal
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {p : ℕ} {q L r : ℝ}

def injections (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) :
    (Bool×Cube p)→X→(X×X)→(X×X)
  | (false,j),x,z => (actualForce F hr hr1 (x,z) j,0)
  | (true,j),x,z => (0,actualForce F hr hr1 (x,z) j)

def weights (p : ℕ) (q L r u : ℝ) : Bool×Cube p→ℝ
  | (false,j) => zeroRowW p q L r u j
  | (true,j) => zeroRowG p u j

def rates (p : ℕ) (q L r u : ℝ) : Bool×Cube p→ℝ
  | (false,j) => Wrate p q L r u j
  | (true,j) => Grate p u j

theorem weight_deriv (u : ℝ) (k : Bool×Cube p) :
    HasDerivAt (fun t=>weights p q L r t k) (rates p q L r u k) u := by
  obtain ⟨b,j⟩ := k
  cases b
  · exact Wderiv p q L r u j
  · exact Gderiv p u j

/-- This finite readout is the actual two-coordinate Φ⁰, on the same
force table and unchanged physical pair, not a surrogate clock. -/
theorem literal (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (x : X) (z : X×X) :
    numerical (injections F hr hr1) (weights p q L r) u x z=phi0 F hr hr1 u (x,z) := by
  rw [phi0_eq]
  unfold numerical
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have hL (g : Cube p→X) : (∑ j,(g j,(0:X)))=((∑ j,g j), (0:X)) := by
    exact (map_sum (ContinuousLinearMap.inl ℝ X X) g Finset.univ).symm
  have hR (g : Cube p→X) : (∑ j,((0:X),g j))=((0:X),∑ j,g j) := by
    exact (map_sum (ContinuousLinearMap.inr ℝ X X) g Finset.univ).symm
  have h₁ : (∑ j : Cube p,weights p q L r u (false,j) • injections F hr hr1 (false,j) x z)=
      ((∑ j,zeroRowW p q L r u j • actualForce F hr hr1 (x,z) j),(0:X)) := by
    refine (Finset.sum_congr rfl (fun j _=>?_)).trans (hL _)
    exact Prod.ext rfl (smul_zero _)
  have h₂ : (∑ j : Cube p,weights p q L r u (true,j) • injections F hr hr1 (true,j) x z)=
      ((0:X),∑ j,zeroRowG p u j • actualForce F hr hr1 (x,z) j) := by
    refine (Finset.sum_congr rfl (fun j _=>?_)).trans (hR _)
    exact Prod.ext (smul_zero _) rfl
  rw [h₁,h₂]
  apply Prod.ext
  · simp only [Prod.fst_add,zero_add]
  · simp only [Prod.snd_add,add_zero]

theorem native_DCT_pair (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (x : X) (z : X×X) (u : ℝ)
    (hF : ∀ t : ℝ, 0<t→t≤1→ContDiff ℝ 1 (F.force t)) :
    let C := injections F hr hr1
    let V := ∑ i,rates p q L r u i • C i x z
    let D := ∑ i,rates p q L r u i • fderiv ℝ (C i x) z
    HasDerivAt (fun t=>phi0 F hr hr1 t (x,z)) V u ∧
      HasDerivAt (fun t=>fderiv ℝ (fun y=>phi0 F hr hr1 t (x,y)) z) D u := by
  intro C V D
  have h₁ (j : Cube p) : ContDiff ℝ 1 (fun y : X×X=>actualForce F hr hr1 (x,y) j) :=
    (actualForce_contDiff F hr hr1 hF one_ne_zero j).comp (contDiff_const.prodMk contDiff_id)
  have h₂ (i : Bool×Cube p) : DifferentiableAt ℝ (C i x) z := by
    obtain ⟨b,j⟩ := i
    cases b
    · exact (((h₁ j).prodMk contDiff_const).differentiable one_ne_zero) z
    · exact ((contDiff_const.prodMk (h₁ j)).differentiable one_ne_zero) z
  have h := finite_fibre C (weights p q L r) (rates p q L r) x z u (weight_deriv u) h₂
  have hE (t : ℝ) : numerical C (weights p q L r) t x=fun y=>phi0 F hr hr1 t (x,y) :=
    funext (literal F hr hr1 t x)
  simpa only [hE] using h

end
end ColdStartV13.VisitImpulsePhi0Frozen

#print axioms ColdStartV13.VisitImpulsePhi0Frozen.native_DCT_pair


namespace ColdStartV13.VisitImpulseSkewCoordinates
open MeasureTheory Finset ContinuousLinearMap Set Filter Metric
open scoped Topology
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]

/-- A spatially varying skew matrix has exactly zero weak contribution
under its actual density. This uses the derivative of the complete
density-times-matrix expression; neither density independence nor a
constant-in-coordinate K is needed. The physical fibre can have the
literal (non-Hilbert) product norm. -/
theorem skew_weighted (m : Measure E) [m.IsAddHaarMeasure]
    (e : I→E) (p φ : E→ℝ) (K : I→I→E→ℝ)
    (hp : Differentiable ℝ p) (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ i j,Differentiable ℝ (K i j))
    (hskew : ∀ i j x,K i j x= -K j i x) :
    let f := fun i x=>fderiv ℝ φ x (e i)
    let g := fun i j x=>p x*K i j x
    (∀ i j, Integrable (fun x=>fderiv ℝ (f i) x (e j)*g i j x) m) →
    (∀ i j, Integrable (fun x=>f i x*fderiv ℝ (g i j) x (e j)) m) →
    (∀ i j, Integrable (fun x=>f i x*g i j x) m) →
    (∫ x,∑ i,∑ j,-(f i x*fderiv ℝ (g i j) x (e j)) ∂m)=0 := by
  intro f g hL hR hP
  have hD : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hf (i : I) : Differentiable ℝ (f i) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).differentiable.comp hD
  have hg (i j : I) : Differentiable ℝ (g i j) := hp.mul (hK i j)
  have hs (i j : I) (x : E) :
      fderiv ℝ (f i) x (e j) = fderiv ℝ (f j) x (e i) := by
    have hfi (k : I) : fderiv ℝ (f k) x =
        (ContinuousLinearMap.apply ℝ ℝ (e k)).comp (fderiv ℝ (fderiv ℝ φ) x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp x (hD x).hasFDerivAt).fderiv
    rw [hfi i,hfi j]
    exact (hφ.contDiffAt (x:=x)).isSymmSndFDerivAt (by norm_num) (e j) (e i)
  let J := fun i j=>∫ x,fderiv ℝ (f i) x (e j)*g i j x ∂m
  have hj (i j : I) : J i j = -J j i := by
    dsimp only [J]
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [hs i j x]
    dsimp only [g]
    rw [hskew i j x,mul_neg,mul_neg]
  have hsum : (∑ i,∑ j,J i j)=0 := by
    have hh : (∑ i,∑ j,J i j)= -(∑ i,∑ j,J i j) := by
      calc
        _ = ∑ i,∑ j,-J j i := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hj i j
        _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    linarith
  have hibp (i j : I) :
      (∫ x,-(f i x*fderiv ℝ (g i j) x (e j)) ∂m)=J i j := by
    rw [integral_neg,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hL i j) (hR i j) (hP i j) (fun x _=>hf i x) (fun x _=>hg i j x),neg_neg]
  have hi (i j : I) : Integrable (fun x=>-(f i x*fderiv ℝ (g i j) x (e j))) m := (hR i j).neg
  calc
    _ = ∑ i,∫ x,∑ j,-(f i x*fderiv ℝ (g i j) x (e j)) ∂m := by
      exact integral_finsetSum (f:=fun i x=>∑ j,-(f i x*fderiv ℝ (g i j) x (e j))) _
        (fun i _=>integrable_finsetSum _ (fun j _=>hi i j))
    _ = ∑ i,∑ j,J i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum (f:=fun j x=>-(f i x*fderiv ℝ (g i j) x (e j))) _ (fun j _=>hi i j)]
      exact Finset.sum_congr rfl fun j _=>hibp i j
    _ = 0 := hsum

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The relative log test pulled back by the actual output chart is
differentiated at the same physical input. This is the chain rule
that turns the zero skew term into a cancellation on the output
velocity; the density is still the input density for the adjoint. -/
theorem pull_relative (T : E→E) (φ : E→ℝ) (W : E→E)
    (hT : Differentiable ℝ T) (hφ : Differentiable ℝ φ) (x : E) :
    fderiv ℝ (φ∘T) x (W x) =
      fderiv ℝ φ (T x) (fderiv ℝ T x (W x)) := by
  rw [fderiv_comp x (hφ (T x)) (hT x)]
  rfl


/-- Cut off the skew matrix, not the relative-log test. The only
boundary cost then contains its first derivative. This avoids any
global Hessian-ratio premise on the transported density. -/
theorem cutoff_weighted (m : Measure E) [m.IsAddHaarMeasure]
    (e : I→E) (p φ χ : E→ℝ) (K : I→I→E→ℝ)
    (hp : ContDiff ℝ 1 p) (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 1 χ)
    (hχs : HasCompactSupport χ)
    (hK : ∀ i j,ContDiff ℝ 1 (K i j))
    (hskew : ∀ i j x,K i j x= -K j i x) :
    let f := fun i x=>fderiv ℝ φ x (e i)
    let g := fun i j x=>p x*K i j x
    let main := fun x=>∑ i,∑ j,-(f i x*fderiv ℝ (g i j) x (e j))
    let bdry := fun x=>∑ i,∑ j,fderiv ℝ χ x (e j)*f i x*g i j x
    (∫ x,χ x*main x ∂m)=(∫ x,bdry x ∂m) := by
  intro f g main bdry
  let K' := fun i j x=>χ x*K i j x
  let g' := fun i j x=>p x*K' i j x
  have hC (i : I) : ContDiff ℝ 1 (f i) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hφ.fderiv_right (m:=1) (by norm_num))
  have hG (i j : I) : ContDiff ℝ 1 (g i j) := hp.mul (hK i j)
  have hGK (i j : I) : ContDiff ℝ 1 (g' i j) := hp.mul (hχ.mul (hK i j))
  have hGS (i j : I) : HasCompactSupport (g' i j) := hχs.mul_right.mul_left
  have hx (i j : I) (x : E) : g' i j x = χ x*g i j x := by simp only [g',K',g]; ring
  have hCut (i j : I) (x : E) :
      fderiv ℝ (g' i j) x (e j) =
      fderiv ℝ χ x (e j)*g i j x + χ x*fderiv ℝ (g i j) x (e j) := by
    rw [funext (hx i j)]
    change fderiv ℝ (χ*g i j) x (e j)=_
    rw [(((hχ.differentiable one_ne_zero) x).hasFDerivAt.mul
        (((hG i j).differentiable one_ne_zero) x).hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have hF (i j : I) : Continuous (fun x=>fderiv ℝ (f i) x (e j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp ((hC i).continuous_fderiv (by norm_num))
  have hGJ (i j : I) : Continuous (fun x=>fderiv ℝ (g' i j) x (e j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp ((hGK i j).continuous_fderiv (by norm_num))
  have hS := skew_weighted m e p φ K' (hp.differentiable one_ne_zero) hφ
    (fun i j=>(hχ.mul (hK i j)).differentiable one_ne_zero)
    (fun i j x=>by change χ x*K i j x= -(χ x*K j i x); rw [hskew i j x,mul_neg])
    (fun i j=>((hF i j).mul (hGK i j).continuous).integrable_of_hasCompactSupport (hGS i j).mul_left)
    (fun i j=>((hC i).continuous.mul (hGJ i j)).integrable_of_hasCompactSupport
      ((hGS i j).fderiv_apply ℝ (e j)).mul_left)
    (fun i j=>((hC i).continuous.mul (hGK i j).continuous).integrable_of_hasCompactSupport (hGS i j).mul_left)
  have hMC : Continuous (fun x=>χ x*main x) := by
    refine hχ.continuous.mul (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=> ?_)
    refine ((hC i).continuous.mul ?_).neg
    exact (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp ((hG i j).continuous_fderiv (by norm_num))
  have hMI : Integrable (fun x=>χ x*main x) m :=
    hMC.integrable_of_hasCompactSupport hχs.mul_right
  have hBI : Integrable bdry m := by
    refine integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=> ?_
    have hX : Continuous (fun x=>fderiv ℝ χ x (e j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp (hχ.continuous_fderiv (by norm_num))
    exact ((hX.mul (hC i).continuous).mul (hG i j).continuous).integrable_of_hasCompactSupport
      ((hχs.fderiv_apply ℝ (e j)).mul_right.mul_right)
  have hJ (x : E) : (∑ i,∑ j,-(f i x*fderiv ℝ (g' i j) x (e j)))=
      χ x*main x-bdry x := by
    simp only [main,bdry,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hCut i j x]
    ring
  change (∫ x,∑ i,∑ j,-(f i x*fderiv ℝ (g' i j) x (e j)) ∂m)=0 at hS
  simp_rw [hJ] at hS
  rw [integral_sub hMI hBI] at hS
  exact sub_eq_zero.mp hS


omit [MeasurableSpace E] [BorelSpace E] in
/-- Arbitrarily large smooth flat cutoffs with a single derivative
majorant, in the original product norm of the augmented fibre. -/
theorem cutoff_family : ∃ χ : ℕ→E→ℝ, ∃ B≥(0:ℝ),
    (∀ n, ContDiff ℝ 1 (χ n) ∧ HasCompactSupport (χ n)) ∧
    (∀ n x,χ n x∈Icc (0:ℝ) 1 ∧ ‖fderiv ℝ (χ n) x‖≤B) ∧
    (∀ x,∀ᶠ n : ℕ in atTop,χ n x=1 ∧ fderiv ℝ (χ n) x=0) := by
  let β : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let a := fun n : ℕ=>((n:ℝ)+1)⁻¹
  let D := fun n : ℕ=>a n • ContinuousLinearMap.id ℝ E
  let χ := fun n x=>β (D n x)
  have hβ : ContDiff ℝ 1 (β : E→ℝ) := β.contDiff
  have hβS : HasCompactSupport (β : E→ℝ) := β.hasCompactSupport
  have hβD := hβ.continuous_fderiv (by norm_num)
  obtain ⟨B₀,hB₀⟩ := hβD.norm.bddAbove_range_of_hasCompactSupport ((hβS.fderiv ℝ).norm)
  let B := max B₀ 0
  have hB : 0≤B := le_max_right _ _
  have hA (n : ℕ) : 0<a n := by dsimp [a]; positivity
  have hA' (n : ℕ) : a n≤1 := by
    dsimp [a]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1)
  have hOp (n : ℕ) : ‖D n‖≤1 := by
    simp only [D,norm_smul,Real.norm_of_nonneg (hA n).le]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (hA n).le).trans
      (by simpa only [mul_one] using hA' n)
  have hDC (n : ℕ) : ContDiff ℝ 1 (χ n) := hβ.comp (D n).contDiff
  have hDS (n : ℕ) : HasCompactSupport (χ n) := by
    rw [hasCompactSupport_def]
    refine (isCompact_closedBall (0:E) (2/a n)).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal ?_ isClosed_closedBall
    intro x hx
    change D n x∈Function.support (β : E→ℝ) at hx
    rw [β.support_eq] at hx
    have hxB : D n x∈ball (0:E) 2 := hx
    have hn : ‖x‖ < 2/a n := by
      apply (lt_div_iff₀ (hA n)).2
      have hx' : a n*‖x‖<2 := by
        simpa only [Metric.mem_ball,dist_zero_right,D,smul_apply,id_apply,norm_smul,
          Real.norm_of_nonneg (hA n).le] using hxB
      simpa only [mul_comm] using hx'
    exact mem_closedBall_zero_iff.mpr hn.le
  refine ⟨χ,B,hB,fun n=>⟨hDC n,hDS n⟩,?_,?_⟩
  · intro n x
    refine ⟨⟨β.nonneg,β.le_one⟩,?_⟩
    change ‖fderiv ℝ (β ∘ D n) x‖≤B
    rw [fderiv_comp x ((hβ.differentiable one_ne_zero) _) (D n).differentiableAt,(D n).fderiv]
    exact ((fderiv ℝ β (D n x)).opNorm_comp_le (D n)).trans
      ((mul_le_mul ((hB₀ (mem_range_self _)).trans (le_max_left _ _)) (hOp n) (norm_nonneg _) hB).trans_eq
        (mul_one _))
  · intro x
    have hRt : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
    filter_upwards [hRt.eventually (eventually_gt_atTop ‖x‖)] with n hn
    have hn' : ∀ᶠ z : E in 𝓝 x, ‖z‖<(n:ℝ)+1 :=
      (continuous_norm.continuousAt (x:=x)).eventually (gt_mem_nhds hn)
    have hconst : χ n =ᶠ[𝓝 x] fun _=>(1:ℝ) := by
      filter_upwards [hn'] with z hz
      apply β.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff]
      change ‖a n • z‖ ≤ 1
      rw [norm_smul,Real.norm_of_nonneg (hA n).le]
      exact (mul_le_mul_of_nonneg_left hz.le (hA n).le).trans_eq
        (by dsimp [a]; exact inv_mul_cancel₀ (by positivity))
    exact ⟨hconst.eq_of_nhds,hconst.fderiv_eq.trans (hasFDerivAt_const (1:ℝ) x).fderiv⟩

/-- Noncompact clock cancellation assumes only the products involving
the actual first derivatives and the actual weighted adjoint. No
Hessian bound for log density is a premise. -/
theorem noncompact (m : Measure E) [m.IsAddHaarMeasure]
    (e : I→E) (p φ : E→ℝ) (K : I→I→E→ℝ)
    (hp : ContDiff ℝ 1 p) (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ i j,ContDiff ℝ 1 (K i j)) (hskew : ∀ i j x,K i j x= -K j i x) :
    let f := fun i x=>fderiv ℝ φ x (e i)
    let g := fun i j x=>p x*K i j x
    let main := fun x=>∑ i,∑ j,-(f i x*fderiv ℝ (g i j) x (e j))
    Integrable main m →
    (∀ i j,Integrable (fun x=>f i x*g i j x) m) →
    (∫ x,main x ∂m)=0 := by
  intro f g main hI hM
  obtain ⟨χ,B,_hB,hC,hχ,hχt⟩ := cutoff_family (E:=E)
  let mₙ := fun n x=>χ n x*main x
  let bₙ := fun n x=>∑ i,∑ j,fderiv ℝ (χ n) x (e j)*f i x*g i j x
  let M := fun x=>∑ i,∑ j,(B*‖e j‖)*‖f i x*g i j x‖
  have hM' : Integrable M m :=
    integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>((hM i j).norm.const_mul _)
  have hmEq (n : ℕ) : (∫ x,mₙ n x ∂m)=∫ x,bₙ n x ∂m :=
    cutoff_weighted m e p φ (χ n) K hp hφ (hC n).1 (hC n).2 hK hskew
  have hmT : Tendsto (fun n=>∫ x,mₙ n x ∂m) atTop (𝓝 (∫ x,main x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x=>‖main x‖) ?_ hI.norm ?_ ?_
    · intro n
      exact (hC n).1.continuous.aestronglyMeasurable.mul hI.aestronglyMeasurable
    · intro n
      filter_upwards with x
      change ‖χ n x*main x‖≤‖main x‖
      rw [norm_mul,Real.norm_of_nonneg (hχ n x).1.1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ n x).1.2
    · filter_upwards with x
      exact tendsto_const_nhds.congr' ((hχt x).mono fun n hn => by
        simp only [mₙ,hn.1,one_mul])
  have hbT : Tendsto (fun n=>∫ x,bₙ n x ∂m) atTop (𝓝 0) := by
    rw [←integral_zero E ℝ]
    refine tendsto_integral_of_dominated_convergence M ?_ hM' ?_ ?_
    · intro n
      apply (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>?_).aestronglyMeasurable
      have h₁ := (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp
        ((hC n).1.continuous_fderiv (by norm_num))
      have h₂ := (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
        (hφ.continuous_fderiv (by norm_num))
      exact (h₁.mul h₂).mul (hp.continuous.mul (hK i j).continuous)
    · intro n
      filter_upwards with x
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=> ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=> ?_)
      rw [mul_assoc,norm_mul]
      exact mul_le_mul_of_nonneg_right (((fderiv ℝ (χ n) x).le_opNorm (e j)).trans
        (mul_le_mul_of_nonneg_right (hχ n x).2 (norm_nonneg _))) (norm_nonneg _)
    · filter_upwards with x
      exact tendsto_const_nhds.congr' ((hχt x).mono fun n hn => by
        simp only [bₙ,hn.2,zero_apply,zero_mul,Finset.sum_const_zero ])
  simp_rw [hmEq] at hmT
  exact tendsto_nhds_unique hmT hbT

end
end ColdStartV13.VisitImpulseSkewCoordinates
#print axioms ColdStartV13.VisitImpulseSkewCoordinates.skew_weighted
#print axioms ColdStartV13.VisitImpulseSkewCoordinates.pull_relative
#print axioms ColdStartV13.VisitImpulseSkewCoordinates.cutoff_weighted
#print axioms ColdStartV13.VisitImpulseSkewCoordinates.noncompact


namespace ColdStartV13.VisitImpulseClockCross
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

variable {E S I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace S] [Fintype I]

/-- Charge the actual tested correction h_A Δ by two original
terms in the clock array bill. The radius may be arbitrarily small;
it is on h_A, not introduced into another coefficient. -/
theorem radius_pair (h : E→L[ℝ]ℝ) (Δ : E) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    |h Δ|≤(‖r⁻¹ • h‖^2+‖Δ‖^2)/2 := by
  have he : r • (r⁻¹ • h)=h := by rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hh : |h Δ|=r*|(r⁻¹ • h) Δ| := by
    calc
      _ = |(r • (r⁻¹ • h)) Δ| := congrArg (fun v : E→L[ℝ]ℝ=>|v Δ|) he.symm
      _ = _ := by rw [smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr]
  calc
    _ = _ := hh
    _ ≤ |(r⁻¹ • h) Δ| := mul_le_of_le_one_left (abs_nonneg _) hr₁
    _ ≤ ‖r⁻¹ • h‖*‖Δ‖ := (r⁻¹ • h).le_opNorm Δ
    _ ≤ _ := by nlinarith only [sq_nonneg (‖r⁻¹ • h‖-‖Δ‖)]

/-- The hhat terms are priced on a single genuine joint law. This
holds in particular with the actual length density and precision
bracket, and does not require independence of Δ and hhat. -/
theorem joint_cross (P : Measure S) (radius : I→S→ℝ)
    (h : I→S→E→L[ℝ]ℝ) (Δ : I→S→E)
    (hr : ∀ i z,0<radius i z) (hr₁ : ∀ i z,radius i z≤1) :
    let D := fun z=>∑ i,(‖(radius i z)⁻¹ • h i z‖^2+‖Δ i z‖^2)
    let C := fun z=>∑ i,h i z (Δ i z)
    Integrable D P → AEStronglyMeasurable C P →
      Integrable C P ∧ |∫ z,C z ∂P|≤(∫ z,D z ∂P)/2 := by
  intro D C hD hC
  have hB (z : S) : ‖C z‖ ≤ D z/2 := by
    simp only [C,D,Real.norm_eq_abs]
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i _=>by
      rw [←div_eq_mul_inv]
      exact radius_pair (h i z) (Δ i z) (hr i z) (hr₁ i z)
  have hDI : Integrable (fun z=>D z/2) P := hD.div_const 2
  have hCI : Integrable C P := hDI.mono' hC (ae_of_all _ hB)
  refine ⟨hCI,?_⟩
  rw [←integral_div]
  exact (abs_integral_le_integral_abs (μ:=P) (f:=C)).trans
    (integral_mono hCI.abs hDI (fun z=>hB z))

/-- The precise tail slack of Eq.(ends) fits in the existing aT term
under the scheduled small-growth consequences a, ξ ≥ ε₀. -/
theorem terminal_slack {a ξ ε I K M : ℝ}
    (hε : 0≤ε) (hε₁ : ε≤1) (ha : ε≤a) (hξ : ε≤ξ)
    (hI : 0≤I) (hK : 0≤K) (hM : 0≤M) :
    ε^4*(1+I+K)≤a*(M+I+ξ*K+ε^2) := by
  have h₂ : ε^2≤ε := by nlinarith only [mul_nonneg hε (sub_nonneg.mpr hε₁)]
  have hₐ : ε^2≤a := h₂.trans ha
  have hₓ : ε^2≤ξ := h₂.trans hξ
  have ha₀ : 0≤a := hε.trans ha
  have h₁ : ε^4≤a*ε^2 := by nlinarith only [mul_le_mul_of_nonneg_right hₐ (sq_nonneg ε)]
  have h₃ : ε^4≤a*ξ := by nlinarith only [mul_le_mul hₐ hₓ (sq_nonneg ε) ha₀]
  have h₄ : ε^4≤a := h₁.trans (mul_le_of_le_one_right ha₀ (h₂.trans hε₁))
  calc
    _ = ε^4+ε^4*I+ε^4*K := by ring
    _ ≤ a*ε^2+a*I+(a*ξ)*K := add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_right h₄ hI))
      (mul_le_mul_of_nonneg_right h₃ hK)
    _ ≤ _ := by nlinarith only [mul_nonneg ha₀ hM]

/-- Small-growth on the original scheduled step count gives ξ ≥ ε₀.
No asymptotic lower bound on the input KL/Fisher is substituted. -/
theorem scheduled_slack {A K s : ℕ} {κ I B M : ℝ}
    (hA : 90≤A) (hCut : A^2≤K) (hDy : K=2^s) (hL : 1≤Precision.bits A K s)
    (hκ : 0≤κ) (hI : 0≤I) (hB : 0≤B) (hM : 0≤M)
    (hGrowth : (Precision.steps A K s κ:ℝ) ≤ (Precision.ε₀ A K)^(-(1/16:ℝ))) :
    let ε := Precision.ε₀ A K
    let ξ := Precision.ξ A K κ
    let a := Precision.a A K
    ε^4*(1+I+B)≤a*(M+I+ξ*B+ε^2) := by
  intro ε ξ a
  have hK : 16≤K := by nlinarith
  have hεp : 0<ε := Precision.ε₀_pos (by omega)
  have hε₁ : ε≤1 := by
    change Precision.ε₀ A K≤1
    rw [Precision.ε₀_dyadic hK hDy]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hq₀ : 0<Precision.q A K := Precision.q_pos (by omega)
  have hq₁ : Precision.q A K≤1 := by
    unfold Precision.q
    have hN : 1≤Precision.n A K := by
      unfold Precision.n Precision.M₀
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN))
  have hAK : A≤K/4 := by
    have ha' : 4*A≤A^2 := by nlinarith
    omega
  have hEa : ε≤a := pow_le_pow_of_le_one hq₀.le hq₁ hAK
  have hξ : 0<ξ := by
    have hm : 0<Precision.m A K κ := Precision.m_pos (by omega) hκ
    dsimp [ξ,Precision.ξ]
    positivity
  have hA₀ : 1≤(A:ℝ) := by exact_mod_cast (by omega : 1≤A)
  have hL₀ : 1≤(Precision.bits A K s:ℝ) := by exact_mod_cast hL
  have hNum : 1≤(A:ℝ)*Precision.bits A K s :=
    by simpa using mul_le_mul hA₀ hL₀ zero_le_one (zero_le_one.trans hA₀)
  have hN : 1/ξ≤(Precision.steps A K s κ:ℝ) :=
    (div_le_div_of_nonneg_right hNum hξ.le).trans (Nat.le_ceil _)
  have hRp : ε^(-(1/16:ℝ))≤ε⁻¹ := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hεp hε₁ (by norm_num)
  have hInv : 1/ξ≤1/ε := by
    rw [one_div ε]
    exact hN.trans (hGrowth.trans hRp)
  have hEξ : ε≤ξ := (one_div_le_one_div hξ hεp).mp hInv
  exact terminal_slack hεp.le hε₁ hEa hEξ hI hB hM

end
end ColdStartV13.VisitImpulseClockCross
#print axioms ColdStartV13.VisitImpulseClockCross.joint_cross
#print axioms ColdStartV13.VisitImpulseClockCross.scheduled_slack


namespace ColdStartV13.VisitImpulseClockTame
open MeasureTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ClockWeightedDivergence ColdStartV13.VisitImpulseNativeClockEnvelope
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitGaussianChartTransport
open scoped ENNReal
noncomputable section

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The normalized output density becomes the actual Gibbs law in
the weighted clock identity, with no change of distribution. -/
theorem gibbs (m : Measure E) [m.IsAddHaarMeasure] (p : E→ℝ)
    [IsProbabilityMeasure (densityLaw m p)]
    (hp : Measurable p) (hpos : ∀ x,0<p x) :
    let U := fun x=> -Real.log (p x)
    law m U=densityLaw m p ∧ Integrable (fun x=>Real.exp (-U x)) m := by
  intro U
  have hM : (∫⁻ x,ENNReal.ofReal (p x) ∂m)=1 := by
    have h := measure_univ (μ:=densityLaw m p)
    rwa [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hP : Integrable p m :=
    (lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
      (ae_of_all _ fun x=>(hpos x).le)).mp (hM.symm ▸ ENNReal.one_ne_top)
  have hInt : (∫ x,p x ∂m)=1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x=>(hpos x).le) hP.aestronglyMeasurable,hM]
    exact ENNReal.toReal_one
  have hE : (fun x=>Real.exp (-U x))=p := by
    funext x
    simp only [U,neg_neg,Real.exp_log (hpos x)]
  refine ⟨?_,hE.symm ▸ hP⟩
  unfold law Measure.tilted densityLaw
  rw [show (∫ x,Real.exp (-U x) ∂m)=1 by rw [hE,hInt]]
  congr 1
  funext x
  rw [div_one,congrFun hE x]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The first-derivative TameRatio is enough. No second derivative
of log p is charged in the noncompact skew proof. -/
theorem score_bound (p : E→ℝ) (h : TameRatio p 1) :
    let U := fun x=> -Real.log (p x)
    ContDiff ℝ 1 U ∧ ∃ D≥(0:ℝ),∀ x, ‖fderiv ℝ U x‖≤D*(1+‖x‖) := by
  intro U
  obtain ⟨hp,A,B,c,b,D,hA,hB,hc,hb,hD,hup,hlo,hR⟩ := h
  have hpos (x : E) : 0<p x :=
    (mul_pos hB (Real.exp_pos _)).trans_le (hlo x)
  refine ⟨(hp.log (fun x=>(hpos x).ne')).neg,D,hD,?_⟩
  intro x
  have hJ : fderiv ℝ U x= -((p x)⁻¹ • fderiv ℝ p x) :=
    (((hp.differentiable one_ne_zero x).hasFDerivAt.log (hpos x).ne').neg).fderiv
  rw [hJ,norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hpos x).le)]
  calc
    _ ≤ (p x)⁻¹*(D*(1+‖x‖)*p x) :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hR x) (inv_nonneg.mpr (hpos x).le)
    _ = _ := by field_simp [(hpos x).ne']


omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem quadraticMoment' {μ : Measure E} [IsFiniteMeasure μ] (hμ : HasMoment μ) :
    Integrable (fun x=> (1+‖x‖)^2) μ := by
  obtain ⟨a,ha,hExp⟩ := hμ
  have hw := (integrable_const (2:ℝ)).add (hExp.const_mul (2/a))
  apply hw.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have he : a*‖x‖^2≤Real.exp (a*‖x‖^2) := by linarith [Real.add_one_le_exp (a*‖x‖^2)]
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0≤2/a)
  have hc : (2/a)*(a*‖x‖^2)=2*‖x‖^2 := by rw [←mul_assoc,div_mul_cancel₀ _ ha.ne']
  rw [hc] at h
  exact (show (1+‖x‖)^2≤2+2*‖x‖^2 by nlinarith [sq_nonneg (‖x‖-1)]).trans (add_le_add le_rfl h)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem linear_memLp {μ : Measure E} [IsFiniteMeasure μ] (hμ : HasMoment μ)
    (g : E→Y) (hg : AEStronglyMeasurable g μ) {B : ℝ} (_hB : 0≤B)
    (hG : ∀ z,‖g z‖≤B*(1+‖z‖)) : MemLp g 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hg).mpr
  refine ((quadraticMoment' hμ).const_mul (B^2)).mono' (hg.norm.pow 2) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hG z) 2

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem pair_integrable {μ : Measure E} [IsFiniteMeasure μ] (hμ : HasMoment μ)
    (A : E→X→L[ℝ]ℝ) (V : E→X)
    (hA : AEStronglyMeasurable A μ) (hV : AEStronglyMeasurable V μ)
    {a b : ℝ} (ha : 0≤a) (_hb : 0≤b)
    (hN : ∀ z,‖A z‖≤a*(1+‖z‖)) (hD : ∀ z,‖V z‖≤b*(1+‖z‖)) :
    Integrable (fun z=>A z (V z)) μ := by
  have hpair : Continuous (fun x : (X→L[ℝ]ℝ)×X=>x.1 x.2) := continuous_fst.clm_apply continuous_snd
  refine ((quadraticMoment' hμ).const_mul (a*b)).mono' (hpair.comp_aestronglyMeasurable (hA.prodMk hV)) ?_
  filter_upwards with z
  calc
    _ ≤ ‖A z‖*‖V z‖ := (A z).le_opNorm _
    _ ≤ (a*(1+‖z‖))*(b*(1+‖z‖)) :=
      mul_le_mul (hN z) (hD z) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Trace integrability follows from a bounded spatial Jacobian on
the actual output law, before any signed expectation is rewritten. -/
theorem trace_integrable {μ : Measure E} [IsFiniteMeasure μ]
    (V : E→E) (hV : ContDiff ℝ 1 V)
    {B : ℝ} (hD : ∀ z,‖fderiv ℝ V z‖≤B) :
    Integrable (divergence V) μ := by
  apply Integrable.of_bound
  · exact ((traceCLM (E:=E)).continuous.comp (hV.continuous_fderiv (by norm_num))).aestronglyMeasurable
  · filter_upwards with z
    change ‖traceCLM (fderiv ℝ V z)‖≤‖traceCLM (E:=E)‖*B
    exact ((traceCLM (E:=E)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD z) (norm_nonneg _))

end
end ColdStartV13.VisitImpulseClockTame
#print axioms ColdStartV13.VisitImpulseClockTame.gibbs
#print axioms ColdStartV13.VisitImpulseClockTame.score_bound
#print axioms ColdStartV13.VisitImpulseClockTame.linear_memLp
#print axioms ColdStartV13.VisitImpulseClockTame.pair_integrable
#print axioms ColdStartV13.VisitImpulseClockTame.trace_integrable


namespace ColdStartV13.VisitImpulsePhysicalCoordinateRN
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Transfer a genuine fibre likelihood calculation to the original
entire array. The retained side is not forgotten, nor is a different
reference measure assigned to it. Includes the changed-reference
root chart as well as each same-reference local block. -/
theorem conjugate (R S₀ : Measure S) [IsFiniteMeasure R] [IsFiniteMeasure S₀]
    (E : S≃ᵐ A) (T : A≃ᵐ A) (j : A→ℝ)
    (hA : (R.map E).map T≪S₀.map E)
    (hJ : (fun z=>llr ((R.map E).map T) (S₀.map E) (T z))=ᵐ[R.map E] j) :
    let C := (E.trans T).trans E.symm
    R.map C≪S₀ ∧ (fun z=>llr (R.map C) S₀ (C z))=ᵐ[R] j ∘ E := by
  intro C
  have hc (z : S) : E (C z)=T (E z) := by simp [C]
  have hCT : (R.map C).map E=(R.map E).map T := by
    rw [Measure.map_map E.measurable C.measurable,Measure.map_map T.measurable E.measurable]
    congr 1
    exact funext hc
  have hUndo (P : Measure S) : (P.map E).map E.symm=P := by
    rw [Measure.map_map E.symm.measurable E.measurable,
      show (E.symm : A→S) ∘ E=id from funext E.symm_apply_apply,Measure.map_id]
  have hac : R.map C≪S₀ := by
    have hh := hA.map E.symm.measurable
    rwa [←hCT,hUndo,hUndo] at hh
  refine ⟨hac,?_⟩
  let : IsFiniteMeasure (R.map C) := inferInstance
  have hR := E.measurableEmbedding.rnDeriv_map (R.map C) S₀
  have hL : (fun z=>llr ((R.map C).map E) (S₀.map E) (E z))=ᵐ[R.map C]
      (fun z=>llr (R.map C) S₀ z) := by
    filter_upwards [hac.ae_eq hR] with z hz
    exact congrArg (fun x : ℝ≥0∞=>Real.log x.toReal) hz
  have hRemap := ae_of_ae_map C.measurable.aemeasurable hL
  have hRead := ae_of_ae_map E.measurable.aemeasurable hJ
  filter_upwards [hRemap,hRead] with z h₁ h₂
  change llr ((R.map C).map E) (S₀.map E) (E (C z))=llr (R.map C) S₀ (C z) at h₁
  change llr ((R.map E).map T) (S₀.map E) (T (E z))=j (E z) at h₂
  rw [hCT,hc] at h₁
  exact h₁.symm.trans h₂

/-- A finite native telescope counts a step only after its actual
RN wedge and its first integrable log defect have been identified. -/
theorem register {R P : Measure S} (C : S≃ᵐ S) (j : S→ℝ)
    (hA : R.map C≪R) (hJ : (fun z=>llr (R.map C) R (C z))=ᵐ[R] j)
    (hI : Integrable j P)
    (tail : List (ColdStartV13.VisitImpulseEntropyChain.Step S))
    (hT : ColdStartV13.VisitImpulseEntropyChain.valid R (P.map C) tail) :
    ColdStartV13.VisitImpulseEntropyChain.valid R P ((C,j)::tail) :=
  ⟨hA,hJ,hI,hT⟩

end
end ColdStartV13.VisitImpulsePhysicalCoordinateRN
#print axioms ColdStartV13.VisitImpulsePhysicalCoordinateRN.conjugate
#print axioms ColdStartV13.VisitImpulsePhysicalCoordinateRN.register

