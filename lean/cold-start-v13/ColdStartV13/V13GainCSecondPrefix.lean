import ColdStartV13.V13GainCSecondForce
import ColdStartV13.V13GainCFirstPrefix
import ColdStartV13.V13ScheduledGainBHFirstRows
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The signed angular gain prefix: exact analytic second derivative

The integration is a fixed bounded linear operator on the genuine
continuous force path. The derivative acts only on the spatial
variable of that path, at the same signed cutoff and terminal width.
Two finite Hilbert tests commute through the signed integral.
-/
namespace ColdStartV13.V13GainCSecondPrefix

open Finset Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.V13GainCFirstCalculus ColdStartV13.V13GainCPathAnalytic
open ColdStartV13.V13GainCRankFourCross ColdStartV13.V13GainCSecondInverseCuts
open ColdStartV13.V13GainPhysicalC
open scoped ContDiff

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Path (I : Type*) [Fintype I] := C(UnitInterval,V I)

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace

omit [DecidableEq I] in
private theorem integrable_run {ν : Measure ℝ} {dg : ℝ→Endo I}
    (hm : StronglyMeasurable dg) (hi : Integrable (fun t=>‖dg t‖) ν)
    (f : Path I) : Integrable (fun t=>dg t (extend f t)) ν := by
  let A : Endo I × V I→V I := fun p=>p.1 p.2
  have hc : Continuous A := continuous_fst.clm_apply continuous_snd
  have hs : StronglyMeasurable (fun t=>dg t (extend f t)) :=
    hc.comp_stronglyMeasurable (hm.prodMk (extend f).continuous.stronglyMeasurable)
  exact (hi.mul_const ‖f‖).mono' hs.aestronglyMeasurable
    (Eventually.of_forall fun t=>(le_opNorm (dg t) (extend f t)).trans
      (mul_le_mul_of_nonneg_left (extend_bound f t) (norm_nonneg _)))

/-- Fixed path integration at the source's absolute signed mass. -/
def signedPath {ν : Measure ℝ} {dg : ℝ→Endo I}
    (hm : StronglyMeasurable dg) (hi : Integrable (fun t=>‖dg t‖) ν) :
    Path I→L[ℝ]V I :=
  LinearMap.mkContinuous
    { toFun := fun f=>∫ t,dg t (extend f t) ∂ν
      map_add' := fun f g=>by
        have he (t : ℝ) : extend (f+g) t=extend f t+extend g t := rfl
        simp_rw [he,map_add]
        exact integral_add (integrable_run hm hi f) (integrable_run hm hi g)
      map_smul' := fun a f=>by
        have he (t : ℝ) : extend (a • f) t=a • extend f t := rfl
        simp_rw [he,map_smul]
        exact integral_smul a _ }
    (∫ t,‖dg t‖ ∂ν) (fun f=>by
      calc
        _ ≤ ∫ t,‖dg t (extend f t)‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ t,‖dg t‖*‖f‖ ∂ν := integral_mono (integrable_run hm hi f).norm
          (hi.mul_const _) (fun t=>(le_opNorm (dg t) (extend f t)).trans
            (mul_le_mul_of_nonneg_left (extend_bound f t) (norm_nonneg _)))
        _ = _ := integral_mul_const _ _)

omit [DecidableEq I] in
private theorem evaluation_norm (t : ℝ) : ‖evaluation (F:=V I) t‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  change ‖extend f t‖≤‖f‖
  exact extend_bound f t

omit [DecidableEq I] in
private theorem testedIntegral {ν : Measure ℝ} {D : Type*} [Fintype D]
    (M : ℝ→I→D→ℝ) (m : ℝ→ℝ) (hm : Integrable m ν)
    (hM : ∀ i q,Integrable (fun t=>M t i q) ν)
    (h : ∀ t,splitBound (M t) (m t)) :
    splitBound (fun i q=>∫ t,M t i q ∂ν) (∫ t,m t ∂ν) := by
  intro u v
  let φ := fun t=>∑ i,u i*action (M t) v i
  have hrow (i : I) : Integrable (fun t=>action (M t) v i) ν :=
    integrable_finsetSum _ (fun q _=>(hM i q).mul_const (v q))
  have hφ : Integrable φ ν :=
    integrable_finsetSum _ (fun i _=>(hrow i).const_mul (u i))
  have he : (∑ i,u i*action (fun j q=>∫ t,M t j q ∂ν) v i) = ∫ t,φ t ∂ν := by
    rw [show (∫ t,φ t ∂ν)=∑ i,∫ t,u i*action (M t) v i ∂ν from
      integral_finsetSum _ (fun i _=>(hrow i).const_mul (u i))]
    apply sum_congr rfl
    intro i _
    rw [integral_const_mul]
    congr 1
    unfold action
    rw [integral_finsetSum _ (fun q _=>(hM i q).mul_const (v q))]
    apply sum_congr rfl
    intro q _
    rw [integral_mul_const]
  rw [he]
  calc
    _ ≤ ∫ t,|φ t| ∂ν := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f:=φ))
    _ ≤ ∫ t,m t*Real.sqrt (energy u)*Real.sqrt (energy v) ∂ν :=
      integral_mono hφ.abs ((hm.mul_const _).mul_const _) (fun t=>h t u v)
    _ = _ := by rw [integral_mul_const,integral_mul_const]

set_option maxHeartbeats 1100000 in
/-- Exact second scaled Hilbert cuts of the true signed Bochner
prefix of DQ. The pointwise source hypotheses concern the actual
force path Q everywhere, not an assumed derivative of the integral.
The analytic conclusion is exactly what the verified inverse uses. -/
theorem true_prefix_second {μ : Measure ℝ} {r ρ b : ℝ} (hr : 0≤r) (hb : 0≤b)
    (dg : ℝ→Endo I) (hdg : StronglyMeasurable dg) (hi : Integrable (fun t=>‖dg t‖) μ)
    (hMass : (∫ t,‖dg t‖ ∂μ)≤2)
    (Q : V I→Path I) (hQ : ContDiff ℝ ω Q) (s : ℝ) (x : V I)
    (hB₂ : ∀ t,secondCuts ρ (fderiv ℝ (fun y=>extend (Q y) t)) x b) :
    let U := fun y=>prefixOperator μ r dg (fun t=>fderiv ℝ (fun z=>extend (Q z) t) y) s
    ContDiff ℝ ω U ∧ secondCuts ρ U x (2*r*b) := by
  intro U
  let ν := μ.restrict (Iic s)
  have hn : Integrable (fun t=>‖dg t‖) ν := hi.restrict
  let T : Path I→L[ℝ]V I := signedPath hdg hn
  let L := r • compL ℝ (V I) (Path I) (V I) T
  let Br := fderiv ℝ Q
  let B := fun t=>fderiv ℝ (fun y=>extend (Q y) t)
  have hBr : ContDiff ℝ ω Br := hQ.fderiv_right (m:=ω) (by simp)
  have hB (t : ℝ) : B t =
      (compL ℝ (V I) (Path I) (V I) (evaluation t)) ∘ Br := by
    funext y
    exact evaluation_fderiv Q (hQ.differentiable (by simp)) t y
  have hB0 (t : ℝ) (y : V I) : ‖B t y‖≤‖Br y‖ := by
    rw [hB t]
    exact (opNorm_comp_le _ _).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (evaluation_norm (I:=I) t) (norm_nonneg (Br y)))
  have hI (y : V I) : Integrable (fun t=>(dg t).comp (B t y)) ν := by
    have hbmeas := (evaluation_first_continuous Q (hQ.differentiable (by simp)) y).stronglyMeasurable
    have hmeas : StronglyMeasurable (fun t=>(dg t).comp (B t y)) :=
      (compL ℝ (V I) (V I) (V I)).continuous₂.comp_stronglyMeasurable (hdg.prodMk hbmeas)
    exact (hn.mul_const ‖Br y‖).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun t=>(opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hB0 t y) (norm_nonneg _)))
  have hU : U=L ∘ Br := by
    funext y
    ext1 v
    change (r • ∫ t,(dg t).comp (B t y) ∂ν : Endo I) v =
      (r • T ((Br y) v) : V I)
    rw [smul_apply,integral_apply (hI y)]
    congr 1
    change (∫ t,dg t (B t y v) ∂ν) = ∫ t,dg t (extend ((Br y) v) t) ∂ν
    apply integral_congr_ae
    exact Eventually.of_forall fun t=>by
      change dg t (B t y v)=dg t (extend ((Br y) v) t)
      rw [hB t]
      rfl
  refine ⟨by rw [hU]; exact L.contDiff.comp hBr,?_⟩
  let P := fun v w=>iteratedFDeriv ℝ 2 Br x (Fin.snoc (fun _ : Fin 1=>v) w)
  have hD (t : ℝ) (v w : V I) : inverseD₂ (B t) x v w=(evaluation t).comp (P v w) := by
    unfold inverseD₂ P
    rw [hB t,(compL ℝ (V I) (Path I) (V I) (evaluation t)).iteratedFDeriv_comp_left
      hBr.contDiffAt (by simp : (2:ℕ∞ω)≤ω)]
    rfl
  have hDU (v w : V I) : inverseD₂ U x v w=L (P v w) := by
    unfold inverseD₂ P
    rw [hU,L.iteratedFDeriv_comp_left hBr.contDiffAt (by simp : (2:ℕ∞ω)≤ω)]
    rfl
  let C := coeff₂ (fun v w=>ρ^2 • inverseD₂ U x v w)
  let A := fun t=>r • dg t
  let G := fun t=>coeff₂ (fun v w=>A t*(ρ^2 • inverseD₂ (B t) x v w))
  have hG (t : ℝ) : twoCuts₂ (G t) (r*‖dg t‖*b) := by
    have hAn : ‖A t‖≤r*‖dg t‖ := by
      change ‖r • dg t‖≤r*‖dg t‖
      rw [norm_smul,Real.norm_of_nonneg hr]
    have hAc : splitBound (linearMatrix (A t)) (r*‖dg t‖) := fun u v=>
      (linearMatrix_splitBound (A t) u v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAn (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))
    change twoCuts₂ (coeff₂ (fun v w=>A t*(ρ^2 • inverseD₂ (B t) x v w))) _
    rw [coeff₂_mul_left]
    exact twoCuts₂_leftMul (by positivity) hb hAc (hB₂ t)
  have hGe (t : ℝ) (i j k l : I) :
      G t i j k l = r*ρ^2*(dg t (extend (P (basisDir l) (basisDir k) (basisDir j)) t)) i := by
    change (A t*(ρ^2 • inverseD₂ (B t) x (basisDir l) (basisDir k))) (basisDir j) i=_
    rw [hD]
    change (r • dg t) ((ρ^2 • (evaluation t).comp (P (basisDir l) (basisDir k)))
      (basisDir j)) i=_
    simp only [smul_apply,comp_apply,map_smul,PiLp.smul_apply,smul_eq_mul]
    change ρ^2*(r*(dg t (extend (P (basisDir l) (basisDir k) (basisDir j)) t)) i)=_
    ring
  have hGi (i j k l : I) : Integrable (fun t=>G t i j k l) ν := by
    have hh := ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).integrable_comp
      (integrable_run hdg hn (P (basisDir l) (basisDir k) (basisDir j)))).const_mul (r*ρ^2)
    simpa only [hGe,Function.comp_apply,PiLp.proj_apply] using hh
  have hCG (i j k l : I) : C i j k l=∫ t,G t i j k l ∂ν := by
    change (ρ^2 • inverseD₂ U x (basisDir l) (basisDir k)) (basisDir j) i=_
    rw [hDU,integral_congr_ae (Eventually.of_forall (fun t=>hGe t i j k l)),integral_const_mul]
    let f := P (basisDir l) (basisDir k) (basisDir j)
    let E := PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i
    change (ρ^2 • (r • T f) : V I) i=r*ρ^2*(∫ t,E (dg t (extend f t)) ∂ν)
    rw [E.integral_comp_comm (integrable_run hdg hn f)]
    simp only [PiLp.smul_apply,smul_eq_mul]
    change ρ^2*(r*(∫ t,dg t (extend f t) ∂ν) i)=r*ρ^2*(∫ t,dg t (extend f t) ∂ν) i
    ring
  let m := fun t=>r*‖dg t‖*b
  have hm : Integrable m ν := (hn.const_mul r).mul_const b
  have hS : twoCuts₂ C (∫ t,m t ∂ν) := by
    constructor
    · have hEq : outputSplit₂ C = fun i q=>∫ t,outputSplit₂ (G t) i q ∂ν :=
        funext fun i=>funext fun q=>hCG i q.2 q.1.1 q.1.2
      rw [hEq]
      exact testedIntegral _ m hm (fun i q=>hGi i q.2 q.1.1 q.1.2) (fun t=>(hG t).1)
    · have hEq : inputSplit₂ C = fun i q=>∫ t,inputSplit₂ (G t) i q ∂ν :=
        funext fun i=>funext fun q=>hCG q.2 i q.1.1 q.1.2
      rw [hEq]
      exact testedIntegral _ m hm (fun i q=>hGi q.2 i q.1.1 q.1.2) (fun t=>(hG t).2)
  have hMass' : (∫ t,‖dg t‖ ∂ν)≤2 :=
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _=>norm_nonneg _) hi).trans hMass
  apply twoCuts₂_mono _ hS
  change (∫ t,r*‖dg t‖*b ∂ν)≤2*r*b
  rw [integral_mul_const,integral_const_mul]
  have hM : r * (∫ t,‖dg t‖ ∂ν) ≤ r*2 := mul_le_mul_of_nonneg_left hMass' hr
  rw [mul_comm r (2:ℝ)] at hM
  exact mul_le_mul_of_nonneg_right hM hb

/-- The same actual B₂ premise from the scheduled bound is consumed
at its numerical source budget; the result is the U₂ premise of the
verified inverse bound, not a putative final C₂ estimate. -/
theorem scheduled_mass_second {μ : Measure ℝ} {r ρ a : ℝ} (hr : 0≤r) (ha : 0≤a)
    (dg : ℝ→Endo I) (hdg : StronglyMeasurable dg) (hi : Integrable (fun t=>‖dg t‖) μ)
    (hMass : (∫ t,‖dg t‖ ∂μ)≤2)
    (Q : V I→Path I) (hQ : ContDiff ℝ ω Q) (s : ℝ) (x : V I)
    (hB₂ : ∀ t,secondCuts ρ (fderiv ℝ (fun y=>extend (Q y) t)) x (196608*a*r)) :
    let U := fun y=>prefixOperator μ r dg (fun t=>fderiv ℝ (fun z=>extend (Q z) t) y) s
    ContDiff ℝ ω U ∧ secondCuts ρ U x (393216*a*r^2) := by
  simpa only [show 2*r*(196608*a*r)=393216*a*r^2 by ring] using
    true_prefix_second hr (by positivity : 0≤196608*a*r) dg hdg hi hMass Q hQ s x hB₂

open ColdStartV13.V13GainCFirstReadPath ColdStartV13.V13GainCPadding
open ColdStartV13.RegSpacePathForces ColdStartV13.ImplicitRowKernelBlocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Instantiate the prefix with the genuine positive-width posterior
force of the given original ordered center. The second-cut premise
is exactly the output of scheduled_actual_B_second_rows. -/
theorem physical_path_prefix_second {μ : Measure ℝ} {r ρ : ℝ} (hr : 0≤r)
    (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hc : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (W : C(UnitInterval,ℝ)) (hW : ∀ s,0<W s) {R : NNReal} (hR : 0<R)
    (hRW : ∀ s,2*(R:ℝ)≤W s)
    (Y : X (ι:=ι)→C(UnitInterval,V ι)) (hY : ContDiff ℝ ω Y)
    (dg : ℝ→Endo (Option Bool×ι)) (hdg : StronglyMeasurable dg)
    (hi : Integrable (fun t=>‖dg t‖) μ) (hMass : (∫ t,‖dg t‖ ∂μ)≤2)
    (s : ℝ) (x : X (ι:=ι))
    (hB₂ : ∀ t,secondCuts ρ (fderiv ℝ (actualPaddedQ F W Y t)) x (196608*(a:ℝ)*r)) :
    let U := fun y=>prefixOperator μ r dg (fun t=>fderiv ℝ (actualPaddedQ F W Y t) y) s
    ContDiff ℝ ω U ∧ secondCuts ρ U x (393216*(a:ℝ)*r^2) := by
  let Q := mapPath (inj (ι:=ι)) ∘ pathForce F hZ W hW ∘ Y
  have hP : ContDiff ℝ ω (pathForce F hZ W hW) :=
    contDiff_iff_contDiffAt.mpr (fun y=>(pathForce_analytic F ha hF hc hL hZ W hW hR hRW y).contDiffAt)
  have hQ : ContDiff ℝ ω Q := (mapPath (inj (ι:=ι))).contDiff.comp (hP.comp hY)
  have he (t : ℝ) : (fun y=>extend (Q y) t)=actualPaddedQ F W Y t := rfl
  have hRow (t : ℝ) : secondCuts ρ (fderiv ℝ (fun y=>extend (Q y) t)) x (196608*(a:ℝ)*r) := by
    rw [he t]
    exact hB₂ t
  have h := scheduled_mass_second (I:=Option Bool×ι) (ρ:=ρ) hr a.coe_nonneg dg hdg hi hMass Q hQ s x hRow
  simpa only [he] using h

end
end ColdStartV13.V13GainCSecondPrefix

/-!
# Second derivative of the literal scheduled angular gain prefix
Both end cuts are computed on the same ordered center witness
from the verified B₂ source rows. No force-jet or integration
premise remains at this call site.
-/
namespace ColdStartV13.V13ScheduledGainUSecondRows

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13GainCPadding ColdStartV13.V13GainPhysicalC
open ColdStartV13.V13GainCOrderedPhysical ColdStartV13.V13GainCAngularPath
open ColdStartV13.V13GainCFirstReadPath ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCSecondPrefix ColdStartV13.V13GainCSecondInverseCuts
open ColdStartV13.V13GainCSecondForce ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open private ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff Topology

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1400000 in
theorem scheduled_actual_U_second_rows
    {V₀ : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ V₀) (hdU : Differentiable ℝ V₀)
    (hLip : ∀ x y,‖fderiv ℝ V₀ x-fderiv ℝ V₀ y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,V₀ x₀≤V₀ x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    let ρ := radial t θ
    let g := orderedGain t θ
    let d : GainInput (J:=Bool) (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let F := scaledPotential V₀ a
    ∃ Y : GainInput (J:=Bool) (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
        posteriorForce F (extend (width r t θ) s) (extend (Y y) s) ∂pathMeasure) ∧
      ∀ s,
        let U := fun y=>prefixOperator observationMeasure r
          (fun j=>padGain (orderedDg (ι:=ι) t θ j))
          (fun j=>fderiv ℝ (actualPaddedQ F (width r t θ) Y j) y) s
        ContDiff ℝ ω U ∧ ∀ x,secondCuts ρ U x (393216*(a:ℝ)*r^2) := by
  intro a R t θ ρ g d w F
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by linarith : 0<1-t^2-θ^2)
  let W := width r t θ
  let η : NNReal := ⟨r*ρ/2,by positivity⟩
  have hWp (s : UnitInterval) : 0<W s := (mul_pos hr hρ).trans_le
    (width_bounds hr hr1 hDisk s).2.1
  have hWη (s : UnitInterval) : 2*(η:ℝ)≤W s := by
    change 2*(r*ρ/2)≤W s
    rw [show 2*(r*ρ/2)=r*ρ by ring]
    exact (width_bounds hr hr1 hDisk s).2.1
  have ha : 0<a := Precision.a_pos hK
  have hLu : LipschitzWith 1 (fderiv ℝ V₀) := LipschitzWith.of_dist_le_mul
    (fun x y=>by simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hLip x y)
  have hUc : ContDiff ℝ 1 V₀ := contDiff_one_iff_fderiv.mpr ⟨hdU,hLu.continuous⟩
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hFc : ContDiff ℝ 1 F := hUc.comp (show ContDiff ℝ 1 (fun u : V ι=>Real.sqrt (a:ℝ) • u) by fun_prop)
  have hSF : StrongConvexOn univ ((a:ℝ)*κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn a.coe_nonneg hsc
  have hCV : ConvexOn ℝ univ F := strongConvexOn_zero.mp (hSF.mono (by positivity))
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable (show (0:ℝ)<a from ha)
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  obtain ⟨Y,hY,hEq,hB₂⟩ := scheduled_actual_B_second_rows hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  let μ := observationMeasure
  let dg := orderedDg (ι:=ι) t θ
  let Dg := fun s=>padGain (dg s)
  have hdg : StronglyMeasurable dg := ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas t θ
  have hDg : StronglyMeasurable Dg :=
    ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator hdg stronglyMeasurable_const
  have ht : |t|≤1 := by
    have h : t^2≤(1:ℝ)^2 := by nlinarith [sq_nonneg θ]
    simpa only [abs_one] using sq_le_sq.mp h
  have hθ : |θ|≤1 := by
    have h : θ^2≤(1:ℝ)^2 := by nlinarith [sq_nonneg t]
    simpa only [abs_one] using sq_le_sq.mp h
  obtain ⟨hdgI,hdgMass⟩ := ordered_dg_mass (ι:=ι) t θ ht hθ
  have hdle (s : ℝ) : ‖Dg s‖≤‖dg s‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) proj_norm_le)
  have hi : Integrable (fun t=>‖Dg t‖) μ :=
    hdgI.mono' hDg.norm.aestronglyMeasurable (Eventually.of_forall fun s=>by simpa using hdle s)
  have hm : (∫ t,‖Dg t‖ ∂μ)≤2 := (integral_mono hi hdgI hdle).trans hdgMass
  refine ⟨Y,hY,hEq,fun s=>?_⟩
  have hh (x : X (ι:=ι)) := physical_path_prefix_second hr.le F ha hFc hCV hLF hZ
    W hWp (R:=η) (by change 0<r*ρ/2; positivity) hWη Y hY Dg hDg hi hm s x
    (fun j=>(hB₂ j x).1)
  exact ⟨(hh 0).1,fun x=>(hh x).2⟩

end
end ColdStartV13.V13ScheduledGainUSecondRows
