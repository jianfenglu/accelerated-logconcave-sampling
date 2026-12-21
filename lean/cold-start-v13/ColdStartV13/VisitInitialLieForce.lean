import ColdStartV13.QuadratureTensor
import ColdStartV13.GainHeatScalarLaw
import ColdStartV13.GainActualForwardClock

/-! Literal normalized initial force jets along the physical scalar gain flow.
The state-space recurrence is useful for pricing Gaussian moments without
postulating a path or any higher-order smoothness of the original prior. -/
namespace ColdStartV13.VisitInitialLieForce
open Set MeasureTheory Filter
open scoped ContDiff NNReal Topology
open ColdStartV13.GainAngleFlow ColdStartV13.GainActualForwardClock
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.GaussianConvolution ColdStartV13.QuadratureTensor
open ColdStartV13.GainHeatScalarLaw ColdStartV13.GaussianObservation ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def raw (f : ℝ → E → E) (X : E) (p : ℝ×E) : E :=
  f (Real.sqrt (1-(p.1/2)^2)) (X+(p.1/2) • p.2)

def velocity (f : ℝ → E → E) (X : E) (p : ℝ×E) : ℝ×E :=
  (1,(-1/2:ℝ) • raw f X p)

/-- State-space Lie derivatives; there is no formal jet or arbitrary field
in this definition. Both width and velocity use the physical posterior. -/
def jet (f : ℝ → E → E) (X : E) : ℕ → (ℝ×E) → E
  | 0 => raw f X
  | n+1 => fun p => fderiv ℝ (jet f X n) p (velocity f X p)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem jet_smooth {f : ℝ → E → E} (X : E) {S : Set (ℝ×E)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ (raw f X) S) (n : ℕ) :
    ContDiffOn ℝ ∞ (jet f X n) S := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    have hV : ContDiffOn ℝ ∞ (velocity f X) S :=
      contDiffOn_const.prodMk (contDiffOn_const.smul hF)
    exact (ih.fderiv_of_isOpen hS (by simp)).clm_apply hV

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem raw_smooth {f : ℝ → E → E} (X : E) {S : Set (ℝ×E)}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (hrad : ∀ p ∈ S, 0 < 1-(p.1/2)^2) : ContDiffOn ℝ ∞ (raw f X) S := by
  have hscalar : ContDiff ℝ ∞ (fun p : ℝ×E => 1-(p.1/2)^2) := by fun_prop
  have hw := hscalar.contDiffOn.sqrt (s:=S) (fun p hp => (hrad p hp).ne')
  have hc : ContDiff ℝ ∞ (fun p : ℝ×E => X+(p.1/2) • p.2) := by fun_prop
  let P := fun p : ℝ×E => (Real.sqrt (1-(p.1/2)^2),X+(p.1/2) • p.2)
  have hP : ContDiffOn ℝ ∞ P S := hw.prodMk hc.contDiffOn
  have hPS : MapsTo P S (Ioi (0:ℝ) ×ˢ (univ : Set E)) := fun p hp => ⟨Real.sqrt_pos.mpr (hrad p hp),mem_univ _⟩
  change ContDiffOn ℝ ∞ ((Function.uncurry f) ∘ P) S
  exact hF.comp hP hPS

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
private theorem time_slice (G : ℝ×E→E) (h : ContinuousOn G (unit ×ˢ univ)) (z : E)
    {v : ℝ} (hv : v∈unit) : ContinuousOn (fun t => G (t,z)) (Icc 0 v) :=
  h.comp (continuous_id.prodMk (continuous_const (y:=z))).continuousOn
    (fun _ hh => ⟨(Icc_subset_Icc_right hv.2) hh,mem_univ _⟩)
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 300000 in
/-- Using the original C¹ and Lipschitz-gradient target hypotheses alone,
construct one true scalar gain solution and a tower of all physical
normalized-time force derivatives on [0,1], simultaneously for all seeds.
Every order is jointly continuous in time and seed; this does not assert
a high-order dimension-independent moment bound. The exact center integral
discharges the physical nodal force hypothesis in the Fejér fit. -/
theorem actual_force_jet_tower_continuous_seeds {U : E→ℝ} {κ a : ℝ}
    (hk : 1 ≤ κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (X : E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    ∃ A : ℝ→E→E, (∀ v∈unit, Continuous (A v)) ∧
      (∀ z, A 0 z=z) ∧
      (∀ v∈unit, ∀ z, HasDerivAt (fun s => A s z) ((-1/2:ℝ) • raw f X (v,A v z)) v) ∧
      (∀ n, ContinuousOn (fun p : ℝ×E => jet f X n (p.1,A p.1 p.2)) (unit ×ˢ univ)) ∧
      (∀ n v, v∈unit → ∀ z, HasDerivAt (fun s => jet f X n (s,A s z)) (jet f X (n+1) (v,A v z)) v) ∧
      (∀ v∈unit, ∀ z, X+(v/2) • (z-(1/2:ℝ) • (∫ s in (0:ℝ)..v, jet f X 0 (s,A s z))) = X+(v/2) • A v z) ∧
      (∀ v ∈ unit, (stdGaussian E).map (A v) =
        (linearObservationJoint (gibbs F) X 1 (v/2) (Real.sqrt (1-(v/2)^2))).fst) := by
  intro F f
  have hF : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    contDiffOn_infty.2 (fun n => actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode n)
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hLipF : ∀ q, 0 < q → q ≤ 1 → LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode
  obtain ⟨e,b,he,hb,B,hB,hB₀,_,hpos,hODE⟩ :=
    smooth_even_angle_flow (r:=1) (s:=1/2) (by norm_num) (by norm_num) (by norm_num)
      f (hF.of_le (by simp)) K hLipF
  let A := fun v z => B (v/2) 0 X z
  let O := Ioo (-(2*b)) (2*b)
  let S := O ×ˢ (univ : Set E)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hvO : unit ⊆ O := by intro v hv; exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hhalfO {v : ℝ} (hv : v ∈ O) : v/2 ∈ Ioo (-b) b := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hrad (p : ℝ×E) (hp : p∈S) : 0 < 1-(p.1/2)^2 := by
    simpa using hpos (p.1/2) (hhalfO hp.1) 0 (by simpa using he.le)
  have hsmooth := raw_smooth X hF hrad
  have hA (v : ℝ) (hv : v∈O) (z : E) :
      HasDerivAt (fun s => A s z) ((-1/2:ℝ) • raw f X (v,A v z)) v := by
    have h := hODE (v/2) (hhalfO hv) 0 (by simpa using he.le) X z
    have hT := (hasDerivAt_id v).div_const 2
    have hh := h.scomp v hT
    simpa [A,raw,Function.comp_def,smul_smul,neg_div,neg_smul] using hh
  have hstate : ContinuousOn (fun p : ℝ×E => (p.1,A p.1 p.2)) S := by
    have hparam : Continuous (fun p : ℝ×E => (p.1/2,(0:ℝ),X,p.2) : (ℝ×E)→AngleState E) := by fun_prop
    have hPH : MapsTo (fun p : ℝ×E => (p.1/2,(0:ℝ),X,p.2) : (ℝ×E)→AngleState E) S
        (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))) := fun _ hp => ⟨hhalfO hp.1,mem_univ _⟩
    exact continuous_fst.continuousOn.prodMk (hB.continuousOn.comp hparam.continuousOn hPH)
  have hjet (n : ℕ) : ContinuousOn (fun p : ℝ×E => jet f X n (p.1,A p.1 p.2)) (unit ×ˢ univ) :=
    (((jet_smooth X hS hsmooth n).continuousOn.comp hstate (fun _ hp => ⟨hp.1,mem_univ _⟩)).mono
      (fun _ hp => ⟨hvO hp.1,mem_univ _⟩))
  have hA₀ (z : E) : A 0 z = z := by simpa [A] using hB₀ 0 X z
  have hlaw (v : ℝ) (hv : v∈unit) : (stdGaussian E).map (A v) =
      (linearObservationJoint (gibbs F) X 1 (v/2) (Real.sqrt (1-(v/2)^2))).fst := by
    apply v13_axis_observation_map hk ha zero_lt_one le_rfl hU hsc hLip x₀ hmode
      (show 0 < (1/2:ℝ) by norm_num) hb he X B hB₀ hB hpos hODE
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hseed (v : ℝ) (hv : v∈unit) : Continuous (A v) := by
    have hh : ContinuousOn (fun z : E => (v,z)) univ := (continuous_const.prodMk continuous_id).continuousOn
    have hm : MapsTo (fun z : E => (v,z)) univ S := fun z _ => ⟨hvO hv,mem_univ _⟩
    exact continuous_snd.comp (continuousOn_univ.mp (hstate.comp hh hm))
  refine ⟨A,hseed,hA₀,(fun v hv => hA v (hvO hv)),hjet,?_,?_,hlaw⟩
  · intro n v hv z
    have hp : (v,A v z)∈S := ⟨hvO hv,mem_univ _⟩
    have hJ := ((jet_smooth X hS hsmooth n).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
    exact hJ.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_id v).prodMk (hA v (hvO hv) z))
  · intro v hv z
    have hsub : Icc (0:ℝ) v ⊆ unit := Icc_subset_Icc_right hv.2
    let Q := fun s => jet f X 0 (s,A s z)
    have hQ : ContinuousOn Q (Icc 0 v) := time_slice (fun p : ℝ×E => jet f X 0 (p.1,A p.1 p.2)) (hjet 0) z hv
    have hAc : ContinuousOn (fun s=>A s z) (Icc 0 v) := fun s h =>
      (hA s (hvO (hsub h)) z).continuousAt.continuousWithinAt
    have hi := (hQ.intervalIntegrable_of_Icc (μ:=volume) hv.1).smul (-1/2:ℝ)
    have hD : ∀ s∈Ioo (0:ℝ) v, HasDerivAt (fun u=>A u z) ((-1/2:ℝ) • Q s) s :=
      fun s hs => hA s (hvO (hsub (Ioo_subset_Icc_self hs))) z
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1 hAc hD hi
    change (∫ s in (0:ℝ)..v, (-1/2:ℝ) • Q s) = A v z - A 0 z at hFTC
    rw [intervalIntegral.integral_smul,hA₀] at hFTC
    change X+(v/2) • (z-(1/2:ℝ) • (∫ s in (0:ℝ)..v, Q s)) = X+(v/2) • A v z
    apply congrArg (fun y : E => X+(v/2) • y)
    rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring,neg_smul] at hFTC
    rw [eq_add_of_sub_eq hFTC.symm]
    abel
theorem actual_force_jet_tower {U : E→ℝ} {κ a : ℝ}
    (hk : 1 ≤ κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (X : E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    ∃ A : ℝ→E→E,
      (∀ z, A 0 z=z) ∧
      (∀ v∈unit, ∀ z, HasDerivAt (fun s => A s z) ((-1/2:ℝ) • raw f X (v,A v z)) v) ∧
      (∀ n, ContinuousOn (fun p : ℝ×E => jet f X n (p.1,A p.1 p.2)) (unit ×ˢ univ)) ∧
      (∀ n v, v∈unit → ∀ z, HasDerivAt (fun s => jet f X n (s,A s z)) (jet f X (n+1) (v,A v z)) v) ∧
      (∀ v∈unit, ∀ z, X+(v/2) • (z-(1/2:ℝ) • (∫ s in (0:ℝ)..v, jet f X 0 (s,A s z))) = X+(v/2) • A v z) ∧
      (∀ v ∈ unit, (stdGaussian E).map (A v) =
        (linearObservationJoint (gibbs F) X 1 (v/2) (Real.sqrt (1-(v/2)^2))).fst) := by
  obtain ⟨A,_,h⟩ := actual_force_jet_tower_continuous_seeds hk ha hU hsc hLip x₀ hmode X
  exact ⟨A,h⟩
end
end ColdStartV13.VisitInitialLieForce