import ColdStartV13.V13GainCSecondSandwich
import ColdStartV13.V13SignedCenterUnique
import ColdStartV13.V13ScheduledAngularCFirst
import ColdStartV13.V13GainCSecondIntegral
import ColdStartV13.V13GainCSecondMeasurable

/-! Source-chart assembly of the exact twice-differentiated signed C.
First and second row data are attached to one center using uniqueness
of the literal signed ordered continuum fixed point. -/
namespace ColdStartV13.V13ScheduledAngularCSecond

open Finset Set Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.V13GainCFirstTensor
open ColdStartV13.V13GainCFirstCalculus ColdStartV13.V13GainCRankFourCross
open ColdStartV13.V13GainCSecondInverseCuts ColdStartV13.V13GainCSecondDifferential
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainCFirstSandwich
open ColdStartV13.V13GainCFirstPrefix ColdStartV13.V13GainCFirstIntegral
open ColdStartV13.V13GainCFirstAssemble ColdStartV13.V13GainCSecondSandwich
open ColdStartV13.V13GainCPadding ColdStartV13.V13GainCOrderedPhysical
open ColdStartV13.V13GainCAngularPath ColdStartV13.V13GainCPathFromRows
open ColdStartV13.V13GainCFirstHessian ColdStartV13.V13GainCFirstReadPath
open ColdStartV13.V13ScheduledGainBHFirstRows
open ColdStartV13.V13GainCSecondHessian ColdStartV13.V13SignedCenterUnique
open ColdStartV13.V13GainCSecondIntegral ColdStartV13.V13GainCSecondMeasurable
open ColdStartV13.V13GainCFirstActualColumns
open ColdStartV13.V13GainProductSobolev
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13ScheduledAngularC
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open private ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.prefix_stronglyMeasurable from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff Topology

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Jacobian I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Jacobian I) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 900000 in
theorem firstCuts_prefixOperator_exact {μ : Measure ℝ} {r a ρ b d : ℝ}
    (hr : 0≤r) (ha : 0≤a) (hb : 0≤b) (_hd : 0≤d)
    (dg : ℝ→Endo I) (B : ℝ→V I→Endo I) (s : ℝ)
    (hdg : StronglyMeasurable dg) (hi : Integrable (fun t=>‖dg t‖) μ)
    (hm : (∫ t,‖dg t‖ ∂μ)≤2)
    (hB₀ : ∀ t y,‖B t y‖≤32*a*r)
    (hB : ∀ t,Differentiable ℝ (B t))
    (hB₁ : ∀ y t,firstCuts ρ (B t) y b)
    (hBD : ∀ y t,‖fderiv ℝ (B t) y‖≤d)
    (hBm : ∀ y,StronglyMeasurable (fun t=>B t y))
    (hBDm : ∀ y,StronglyMeasurable (fun t=>fderiv ℝ (B t) y))
    (x : V I) :
    firstCuts ρ (fun y=>prefixOperator μ r dg (fun t=>B t y) s) x (2*r*b) := by
  let ν := μ.restrict (Iic s)
  let F (y : V I) (t : ℝ) := (dg t).comp (B t y)
  let L (t : ℝ) := compL ℝ (V I) (V I) (V I) (dg t)
  let D (y : V I) (t : ℝ) := (L t).comp (fderiv ℝ (B t) y)
  let P := fun y=>∫ t,F y t ∂ν
  have hL : StronglyMeasurable L :=
    (compL ℝ (V I) (V I) (V I)).continuous.comp_stronglyMeasurable hdg
  have hF (y : V I) : StronglyMeasurable (F y) :=
    (compL ℝ (V I) (V I) (V I)).continuous₂.comp_stronglyMeasurable (hdg.prodMk (hBm y))
  have hD (y : V I) : StronglyMeasurable (D y) :=
    (compL ℝ (V I) (Endo I) (Endo I)).continuous₂.comp_stronglyMeasurable
      (hL.prodMk (hBDm y))
  have hLnorm (t : ℝ) : ‖L t‖≤‖dg t‖ :=
    ((compL ℝ (V I) (V I) (V I)).le_opNorm (dg t)).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (norm_compL_le ℝ (V I) (V I) (V I)) (norm_nonneg _)))
  have hDom (t : ℝ) (y : V I) : ‖D y t‖≤‖dg t‖*d :=
    (opNorm_comp_le _ _).trans (mul_le_mul (hLnorm t) (hBD y t) (norm_nonneg _) (norm_nonneg _))
  have hDer (y : V I) (t : ℝ) : HasFDerivAt (fun z=>F z t) (D y t) y :=
    (L t).hasFDerivAt.comp y (hB t y).hasFDerivAt
  have hI (y : V I) : Integrable (F y) ν :=
    (hi.restrict.mul_const _).mono' (hF y).aestronglyMeasurable
      (Eventually.of_forall fun t=>(opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hB₀ t y) (norm_nonneg _)))
  have hCuts (y : V I) (t : ℝ) : twoCuts (jacobianCoeff (ρ • D y t)) (‖dg t‖*b) := by
    have h := firstCuts_comp ρ (differentiableAt_const (dg t)) (hB t y)
      (norm_nonneg _) (show 0≤32*a*r by positivity) (le_refl (0:ℝ)) hb
      le_rfl (hB₀ t y) (firstCuts_const (dg t) y ρ) (hB₁ y t)
    rw [firstCuts,(hDer y t).fderiv,zero_mul,add_zero] at h
    exact h
  have hDom' : ∀ᵐ t ∂ν,∀ y∈(univ : Set (V I)),‖D y t‖≤‖dg t‖*d :=
    Eventually.of_forall fun t y _=>hDom t y
  have hDer' : ∀ᵐ t ∂ν,∀ y∈(univ : Set (V I)),HasFDerivAt (fun z=>F z t) (D y t) y :=
    Eventually.of_forall fun t y _=>hDer y t
  have hP : Differentiable ℝ P := fun y=>
    differentiableAt_path_integral F D y univ_mem
      (Eventually.of_forall fun x=>(hF x).aestronglyMeasurable) (hI y)
      (hD y).aestronglyMeasurable _ (hi.restrict.mul_const d) hDom' hDer'
  have hP₁ : firstCuts ρ P x (∫ t,‖dg t‖*b ∂ν) :=
    firstCuts_integral F D x ρ univ_mem
      (Eventually.of_forall fun x=>(hF x).aestronglyMeasurable) (hI x)
      (hD x).aestronglyMeasurable _ (hi.restrict.mul_const d) hDom' hDer'
      _ (hi.restrict.mul_const b) (Eventually.of_forall (hCuts x))
  have hbnd : (∫ t,‖dg t‖*b ∂ν)≤2*b := by
    rw [integral_mul_const]
    apply mul_le_mul_of_nonneg_right _ hb
    exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _=>norm_nonneg _) hi).trans hm
  have hc := firstCuts_smul (hP x) hP₁ r
  apply twoCuts_mono _ hc
  rw [abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left hbnd hr).trans_eq (by ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000 in
theorem actual_original_angular_second {r R L t θ a : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (hρ : 0<radial t θ) (ha : 0≤a) (ha₁ : a≤1/128)
    (hL : 2≤L) (geom : Geometry R L t θ)
    (B₀ : Joint (ι:=ι)→ℝ→Joint (ι:=ι)→L[ℝ]V ι)
    (H₀ : Joint (ι:=ι)→ℝ→V ι→L[ℝ]V ι)
    (hh : AngularRows a r (radial t θ) B₀ H₀)
    (hH₂ : ∀ t',ContDiff ℝ ω (fun y=>padPhysical (H₀ y t')) ∧
      ∀ x,secondCuts (radial t θ) (fun y=>padPhysical (H₀ y t')) x (528*a))
    (hU₂ : ∀ s,
      let U := fun y=>prefixOperator observationMeasure r
        (fun t'=>padGain (orderedDg (ι:=ι) t θ t')) (fun t'=>padRead (B₀ y t')) s
      ContDiff ℝ ω U ∧ ∀ x,secondCuts (radial t θ) U x (393216*a*r^2)) :
    let C := originalAngularC r R L t θ B₀ H₀
    Differentiable ℝ C ∧ Differentiable ℝ (fderiv ℝ C) ∧ ∀ x,secondCuts (radial t θ) C x (L^18) := by
  intro C
  let ρ := radial t θ
  let μ := observationMeasure
  let dg := orderedDg (ι:=ι) t θ
  let Dg := fun s=>padGain (dg s)
  let B := fun s y=>padRead (B₀ y s)
  let H := fun s y=>padPhysical (H₀ y s)
  let U := fun s (y : Joint (ι:=ι))=>prefixOperator μ r Dg (fun t=>B t y) s
  let J₀ := fun s (y : Joint (ι:=ι))=>prefixInverse μ r Dg (fun t=>B t y) s
  let h := (ρ^2)⁻¹ • angularTangent (ι:=ι) R L
  let M := (inj (ι:=ι)).comp h.adjoint
  have hhn : ‖h‖≤2/L := angularTangent_norm geom
  have hM : ‖M‖≤2/L := calc
    _ ≤ ‖inj (ι:=ι)‖*‖h.adjoint‖ := opNorm_comp_le _ _
    _ ≤ 1*(2/L) := mul_le_mul inj_norm_le
      (by simpa only [LinearIsometryEquiv.norm_map] using hhn) (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul]
  have hhP : ‖padGain h‖≤2/L :=
    (opNorm_comp_le _ _).trans
      ((mul_le_mul hhn proj_norm_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hdg : StronglyMeasurable dg := ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas t θ
  have hDg : StronglyMeasurable Dg :=
    ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator hdg stronglyMeasurable_const
  have ht : |t|≤1 := by rw [abs_of_nonneg geom.time_lo]; exact geom.time_hi.trans geom.endpoint_bounds.2.1
  have hθ : |θ|≤1 := geom.angle.trans (by
    apply (div_le_one (by linarith : 0<L)).mpr
    nlinarith [geom.ratio_pos,geom.ratio_hi,geom.precision])
  obtain ⟨hdgI,hdgMass⟩ := ordered_dg_mass (ι:=ι) t θ ht hθ
  have hdle (s : ℝ) : ‖Dg s‖≤‖dg s‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) proj_norm_le)
  have hi : Integrable (fun t=>‖Dg t‖) μ :=
    hdgI.mono' hDg.norm.aestronglyMeasurable (Eventually.of_forall fun s=>by simpa using hdle s)
  have hm : (∫ t,‖Dg t‖ ∂μ)≤2 := (integral_mono hi hdgI hdle).trans hdgMass
  let _ : SFinite μ := by unfold μ observationMeasure; infer_instance
  have hSmall (s : ℝ) (y : Joint (ι:=ι)) : ‖U s y‖≤1/2 := calc
    _ ≤ r*(32*a*r)*2 := prefixOperator_norm_le hr (by positivity) Dg (fun t=>B t y)
      s hi hm (fun t=>hh.b_norm t y)
        (ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator hDg (hh.b_meas y)).aestronglyMeasurable
    _ ≤ 1*(32*(1/128:ℝ)*1)*2 := by gcongr
    _ = _ := by norm_num
  have hJm (y : Joint (ι:=ι)) : StronglyMeasurable (fun t=>J₀ t y) :=
    ColdStartV13.V13GainCOrderedPhysical.prefix_stronglyMeasurable r Dg
      (fun t=>B t y) hDg (hh.b_meas y) (fun s=>(hSmall s y).trans_lt (by norm_num))
  have hJ₀ (s : ℝ) (y : Joint (ι:=ι)) : ‖J₀ s y‖≤2 :=
    ColdStartV13.V13GainBoundedInverse.J_norm_le_two (U s) y (hSmall s y) norm_id_le
  have hU₁ (s : ℝ) (y : Joint (ι:=ι)) : firstCuts ρ (U s) y (4096*a*r^2) := by
    have hn := firstCuts_prefixOperator_exact hr ha (by positivity : 0≤2048*a*r)
      (by positivity : 0≤2048*a*r/ρ) Dg B s hDg hi hm hh.b_norm hh.b_diff
      (fun y j=>hh.b_cut j y) (fun y j=>hh.b_derivative j y) hh.b_meas hh.b_derivative_meas y
    simpa only [U,show (2:ℝ)*r*(2048*a*r)=4096*a*r^2 by ring] using hn
  have hJ₁ (s : ℝ) (y : Joint (ι:=ι)) : firstCuts ρ (J₀ s) y 128 := by
    have h' := ColdStartV13.V13GainCFirstCalculus.firstCuts_inverse (U s)
      ((hU₂ s).1.differentiable (by simp)) (hSmall s) ρ y
      (show 0≤4096*a*r^2 by positivity) (hU₁ s y)
    have har : a*r^2≤1/128 := (mul_le_of_le_one_right ha (pow_le_one₀ hr hr₁)).trans ha₁
    have hcap : 4*(4096*a*r^2)≤128 := calc
      _ = 16384*(a*r^2) := by ring
      _ ≤ 16384*(1/128:ℝ) := mul_le_mul_of_nonneg_left har (by norm_num)
      _ = _ := by norm_num
    exact twoCuts_mono hcap h'
  have hJ₂ (s : ℝ) (y : Joint (ι:=ι)) : secondCuts ρ (J₀ s) y 28672 :=
    scheduledScale_secondCuts_inverse (U s) (hU₂ s).1 (hSmall s) ρ y ha ha₁ hr hr₁
      (hU₁ s y) ((hU₂ s).2 y)
  have hEqC : assembly μ r M (padGain h) Dg J₀ H=C :=
    padded_angular_identification (r:=r) (R:=R) (L:=L) (t:=t) (θ:=θ) B₀ H₀
  rw [← hEqC]
  have h' (x : Joint (ι:=ι)) := exact_angular_second_of_rows hr hr₁ hρ ha ha₁ hL M (padGain h) Dg J₀ H hM hhP
    (fun s=>ColdStartV13.V13GainBoundedInverse.J_contDiff (U s) (hU₂ s).1
      (fun y=>(hSmall s y).trans_lt (by norm_num))) (fun s=>(hH₂ s).1)
    hJ₀ hJ₁ hJ₂ hh.h_norm hh.h_cut (fun s=>(hH₂ s).2) hDg hJm hh.h_meas hi hm x
  exact ⟨(h' 0).1,(h' 0).2.1,fun x=>(h' x).2.2⟩

set_option maxHeartbeats 1500000 in
theorem scheduled_actual_angular_C_second
    {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    let ρ := radial t θ
    let g := orderedGain t θ
    let d : Joint (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let F := scaledPotential U a
    ∃ Y : Joint (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
        posteriorForce F (extend (width r t θ) s) (extend (Y y) s) ∂pathMeasure) ∧
      let Q := fun s y=>posteriorForce F (extend (width r t θ) s) (extend (Y y) s)
      let B := fun y s=>fderiv ℝ (Q s) y
      let H := fun y s=>fderiv ℝ (posteriorForce F (extend (width r t θ) s)) (extend (Y y) s)
      let C := originalAngularC r R L t θ B H
      Differentiable ℝ C ∧ Differentiable ℝ (fderiv ℝ C) ∧ ∀ x,secondCuts ρ C x (L^18) := by
  intro a R t θ ρ g d w F
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hgeom : Geometry R L t θ := by
    obtain ⟨h0,h1⟩ := time_bounds p R hv.1 hv.2
    exact ⟨hR,hR1,hL,h0,h1,tilt_abs (by linarith) hz.1 hz.2⟩
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by linarith : 0<1-t^2-θ^2)
  obtain ⟨Y,hY,hEq,hBH,hH₂,hU₂⟩ := scheduled_same_center_first_second hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  refine ⟨Y,hY,hEq,?_⟩
  intro Q B H C
  have hPrior : AngularRows (a:ℝ) r ρ B H := hBH
  have hB (s : ℝ) : fderiv ℝ (actualPaddedQ F (width r t θ) Y s) =
      fun y=>padRead (B y s) := by
    let E := ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s) (M:=V ι)
    have hQ (y : Joint (ι:=ι)) : DifferentiableAt ℝ (Q s) y := by
      have hprior : DifferentiableAt ℝ (posteriorForce F (extend (width r t θ) s))
          (extend (Y y) s) := by
        have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
        have hdF : Differentiable ℝ F :=
          hdU.comp (show Differentiable ℝ (fun u : V ι=>Real.sqrt (a:ℝ) • u) by fun_prop)
        have hFc := contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
        have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
          scaled_integrable (show (0:ℝ)<a from Precision.a_pos hK)
            (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
              hsc hdU.continuous x₀ hmode)
        have hw : 0<extend (width r t θ) s :=
          (mul_pos hr hρ).trans_le (width_bounds hr hr1 hDisk
            (projIcc (0:ℝ) 1 zero_le_one s)).2.1
        exact ((posteriorForce_contDiff F (Precision.a_pos hK) hFc hLF hZ hw).differentiable (by simp)) _
      exact hprior.comp y (E.differentiableAt.comp y (hY.differentiable (by simp) y))
    funext y
    exact ((inj (ι:=ι)).hasFDerivAt.comp y (hQ y).hasFDerivAt).fderiv
  apply actual_original_angular_second hr.le hr1 hρ a.coe_nonneg (scheduled_a_le hK hn hA)
    hL hgeom B H hPrior hH₂
  intro s
  have hEqU :
      (fun y=>prefixOperator observationMeasure r
        (fun j=>padGain (orderedDg (ι:=ι) t θ j)) (fun j=>padRead (B y j)) s) =
      (fun y=>prefixOperator observationMeasure r
        (fun j=>padGain (orderedDg (ι:=ι) t θ j))
        (fun j=>fderiv ℝ (actualPaddedQ F (width r t θ) Y j) y) s) := by
    funext y
    exact congrArg (fun f=>prefixOperator observationMeasure r
      (fun j=>padGain (orderedDg (ι:=ι) t θ j)) f s)
      (funext fun j=>(congrFun (hB j) y).symm)
  simp_rw [hEqU]
  exact hU₂ s

/-- Gaussian reading of the actual signed C₂. Analyticity of the
outer Bochner integral is not assumed: the two proven derivative
levels suffice, and the two coordinate groups remain in order. -/
theorem sourceCField_second_from_twiceD
    (C : Joint (ι:=ι)→Endo (Option Bool×ι))
    (hC : Differentiable ℝ C) (hCD : Differentiable ℝ (fderiv ℝ C))
    (x : Joint (ι:=ι)) (y : Noise (ι:=ι)) {ρ c : ℝ}
    (h : secondCuts ρ C (x+gaussianInclusion y) c) :
    splitBound (fun p (q : ((Bool×ι)×(Bool×ι))×(Bool×ι))=>
      ColdStartV13.V13GainProductSobolev.D ρ q.1.2 (ColdStartV13.V13GainProductSobolev.D ρ q.1.1 (sourceCField C x p q.2)) y) c := by
  have hId (p : Option Bool×ι) (j k l : Bool×ι) :
      ColdStartV13.V13GainProductSobolev.D ρ l (ColdStartV13.V13GainProductSobolev.D ρ k (sourceCField C x p j)) y =
        (ρ^2 • inverseD₂ C (x+gaussianInclusion y) (basisDir (gaussianIndex l))
          (basisDir (gaussianIndex k))) (basisDir (gaussianIndex j)) p := by
    let Z := Noise (ι:=ι)
    let V₀ := Joint (ι:=ι)
    let S := gaussianInclusion (ι:=ι)
    let P : Endo (Option Bool×ι)→L[ℝ]ℝ :=
      (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Option Bool×ι=>ℝ) p).comp
        (ContinuousLinearMap.apply ℝ V₀ (basisDir (gaussianIndex j)))
    let T := fun z=>fderiv ℝ C z (basisDir (gaussianIndex k))
    let A := fun z : Z=>x+S z
    have hT : Differentiable ℝ T := hCD.clm_apply (differentiable_const _)
    have he : ColdStartV13.V13GainProductSobolev.D ρ k (sourceCField C x p j)=fun z=>ρ*P (T (A z)) := by
      funext z
      rw [sourceCField_D C x z (hC _)]
      simp only [jacobianCoeff,P,T,A,S,smul_apply,PiLp.smul_apply,smul_eq_mul,
        comp_apply,ContinuousLinearMap.apply_apply,PiLp.proj_apply]
    have hA : HasFDerivAt A S y := by
      change HasFDerivAt ((fun _ : Z=>x)+(S : Z→V₀)) S y
      simpa only [zero_add] using (hasFDerivAt_const x y).add (S.hasFDerivAt (x:=y))
    have hd := ((P.hasFDerivAt.comp y ((hT (A y)).hasFDerivAt.comp y hA)).const_smul ρ).fderiv
    let Ev := ContinuousLinearMap.apply ℝ (Endo (Option Bool×ι)) (basisDir (gaussianIndex k))
    have hDT : fderiv ℝ T (A y) = Ev.comp (fderiv ℝ (fderiv ℝ C) (A y)) :=
      (Ev.hasFDerivAt.comp (A y) (hCD (A y)).hasFDerivAt).fderiv
    rw [he]
    unfold ColdStartV13.V13GainProductSobolev.D partialD
    rw [show fderiv ℝ (fun z=>ρ*P (T (A z))) y =
      ρ • P.comp ((fderiv ℝ T (A y)).comp S) from hd,hDT,inverseD₂_nested]
    simp only [P,A,S,Ev,smul_apply,PiLp.smul_apply,smul_eq_mul,comp_apply,
      ContinuousLinearMap.apply_apply,PiLp.proj_apply,gaussianInclusion_basis]
    ring
  simp_rw [hId]
  exact ColdStartV13.ForceCumulantPullback.splitBound_compress h.1
    (Function.Embedding.refl _)
    (Function.Embedding.prodMap (Function.Embedding.prodMap gaussianIndex gaussianIndex) gaussianIndex)

set_option maxHeartbeats 850000 in
theorem scheduled_angular_C_second_gaussian
    {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    let ρ := radial t θ
    let g := orderedGain t θ
    let d : Joint (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let F := scaledPotential U a
    ∃ Y : Joint (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
        posteriorForce F (extend (width r t θ) s) (extend (Y y) s) ∂pathMeasure) ∧
      let Q := fun s y=>posteriorForce F (extend (width r t θ) s) (extend (Y y) s)
      let B := fun y s=>fderiv ℝ (Q s) y
      let H := fun y s=>fderiv ℝ (posteriorForce F (extend (width r t θ) s)) (extend (Y y) s)
      let C := originalAngularC r R L t θ B H
      ∀ x y,splitBound (fun p (q : ((Bool×ι)×(Bool×ι))×(Bool×ι))=>
        ColdStartV13.V13GainProductSobolev.D ρ q.1.2 (ColdStartV13.V13GainProductSobolev.D ρ q.1.1 (sourceCField C x p q.2)) y) (L^18) := by
  intro a R t θ ρ g d w F
  obtain ⟨Y,hY,hEq,hh⟩ := scheduled_actual_angular_C_second hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  refine ⟨Y,hY,hEq,?_⟩
  intro Q B H C x y
  exact sourceCField_second_from_twiceD C hh.1 hh.2.1 x y (hh.2.2 (x+gaussianInclusion y))

end
end ColdStartV13.V13ScheduledAngularCSecond
