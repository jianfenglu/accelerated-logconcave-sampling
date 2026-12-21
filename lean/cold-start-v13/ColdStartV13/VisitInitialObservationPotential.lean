import ColdStartV13.VisitInitialMaterialHeat
import ColdStartV13.VisitInitialMovingDivergence
import ColdStartV13.GainActualForwardClock
/-! Quantitative initial fits: continuity law of the exact displayed-root
observation, directly in normalized score coordinates for material commutation. -/
namespace ColdStartV13.VisitInitialObservationPotential
open Set Filter MeasureTheory ProbabilityTheory Finset InnerProductSpace
open ColdStartV13.VisitInitialMaterialHeat ColdStartV13.VisitInitialMovingDivergence
open ColdStartV13.GaussianSobolev ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature
open ColdStartV13.CurvatureBridge ColdStartV13.GaussianConvolution ColdStartV13.GainActualForwardClock
open ColdStartV13.HeatFlowVelocity ColdStartV13.FisherHeatPointwise ColdStartV13.FisherSpatialCalculus
open ColdStartV13.FisherHeatReaction ColdStartV13.HeatCommutation ColdStartV13.HeatEquation
open ColdStartV13.HeatMomentJoint ColdStartV13.RelativeDeBruijn
open private ColdStartV13.VisitInitialMaterialHeat.coord_eq from ColdStartV13.VisitInitialMaterialHeat
open scoped ContDiff Topology Laplacian NNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "P" => ℝ×E

omit [DecidableEq ι] in
/-- Viscous HJ at every strictly positive variance. The Hamiltonian is
the actual smoothed force squared, even for a mere C¹ prior. -/
private theorem potential_variance {F:E→ℝ} (hF:ContDiff ℝ 1 F)
    {K:ℝ≥0} (hK:LipschitzWith K (gradient F)) (hZ:Integrable (fun z=>Real.exp (-F z)) volume)
    {u:ℝ} (hu:0<u) (y:E) :
    let μ := gibbs F
    let s := Real.sqrt u
    HasDerivAt (fun z=>smoothedPotential μ (Real.sqrt z) y)
      ((Δ (smoothedPotential μ s) y-‖meanForce μ F s y‖^2)/2) u := by
  intro μ s
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let B := EuclideanSpace.basisFun ι ℝ
  have h := ((gaussian_density_heat_PDE μ hu y).log (((gaussian_density_contDiff_pos μ hu).2 y).ne')).neg
  have hP (v:ℝ) (hv:0<v) : logDensity μ v = -(smoothedPotential μ (Real.sqrt v)) := by
    rw [← heatPotential_eq_smoothed μ hv]
    funext z; simp only [logDensity,heatPotential,Pi.neg_apply,neg_neg]
  have he : (fun t=>smoothedPotential μ (Real.sqrt t) y) =ᶠ[𝓝 u] fun t=> -Real.log (density μ t y) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    have h₀ := congrFun (hP t ht) y
    change _ = -logDensity μ t y
    rw [h₀]; simp
  have hR := congrFun (logHeatRate_eq_spatial B μ hu) y
  have hsc : squaredScore B (logDensity μ u) y = ‖meanForce μ F s y‖^2 := by
    let q := meanForce μ F s y
    have hq (j:ι) : gradComponents B (logDensity μ u) y j = -q j := by
      have t := congrFun (ColdStartV13.VisitInitialMaterialHeat.coord_eq hF hK hZ hu (B j)) y
      simpa only [Pi.neg_apply,forceCoord,EuclideanSpace.inner_basisFun_real,B,gradComponents,μ,q,s] using t
    unfold squaredScore dot
    simp_rw [hq,neg_mul_neg,← pow_two]
    exact (EuclideanSpace.real_norm_sq_eq q).symm
  change logHeatRate μ u y = (Δ (logDensity μ u) y + squaredScore B (logDensity μ u) y)/2 at hR
  rw [hsc,hP u hu,laplacian_neg] at hR
  refine (h.congr_deriv ?_).congr_of_eventuallyEq he
  change -((Δ (density μ u) y/2)/density μ u y) = _
  change (Δ (density μ u) y)/(2*density μ u y) = _ at hR
  rw [div_div, hR]
  simp only [Pi.neg_apply]
  ring

def potential (F : E→ℝ) (X:E) (p:P) : ℝ :=
  ‖p.2‖^2/2 + smoothedPotential (gibbs F) (Real.sqrt (1-(p.1/2)^2)) (X+(p.1/2) • p.2)
def drift (F : E→ℝ) (X:E) (p:P) : E :=
  (-1/2:ℝ) • VisitInitialLieForce.raw (meanForce (gibbs F) F) X p

omit [DecidableEq ι] in
private theorem phys_aux {F:E→ℝ} {K:ℝ≥0} (hF:ContDiff ℝ 1 F) (hK:LipschitzWith K (gradient F))
    (hZ:Integrable (fun z=>Real.exp (-F z)) volume) (X:E) (p:P) (hp:(p.1/2)^2<1) :
    let μ := gibbs F
    let g := p.1/2
    let s := Real.sqrt (1-g^2)
    let y := X+g • p.2
    mat (drift F X) (potential F X) p = -(g/2) * Δ (smoothedPotential μ s) y := by
  intro μ g s y
  let f := meanForce μ F s
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let u := 1-g^2
  have hu : 0<u := sub_pos.mpr hp
  have hs : 0<s := Real.sqrt_pos.mpr hu
  let R := fun q:P => smoothedPotential μ (Real.sqrt q.1) q.2
  let B := fun q:P => (1-(q.1/2)^2, X+(q.1/2) • q.2)
  have hRj := smoothed_potential_joint_contDiffOn μ 2
  have hOp : IsOpen (positiveVariance E) := isOpen_lt continuous_const continuous_fst
  have hD : DifferentiableAt ℝ (fun q:P=>smoothedPotential μ q.1 q.2) (s,y) :=
    (hRj.contDiffAt (hOp.mem_nhds hs)).differentiableAt (by norm_num)
  have hD' : DifferentiableAt ℝ R (u,y) := by
    have hrt : DifferentiableAt ℝ (fun q:P=>Real.sqrt q.1) (u,y) := differentiableAt_fst.sqrt hu.ne'
    let G := fun q:P=>(Real.sqrt q.1,q.2)
    have hh : DifferentiableAt ℝ (fun q:P=>smoothedPotential μ q.1 q.2) (G (u,y)) := hD
    exact hh.comp (u,y) (show DifferentiableAt ℝ G (u,y) from hrt.prodMk differentiableAt_snd)
  have hBB : DifferentiableAt ℝ B p := by unfold B; fun_prop
  have hRD : DifferentiableAt ℝ R (B p) := hD'
  have hP : DifferentiableAt ℝ (potential F X) p := by
    have hNs : DifferentiableAt ℝ (fun q:P=>‖q.2‖^2/2) p :=
      by
        simp only [div_eq_mul_inv]; exact (DifferentiableAt.norm_sq ℝ (show DifferentiableAt ℝ (Prod.snd : P→E) p from differentiableAt_snd)).mul (differentiableAt_const _)
    exact hNs.add (hRD.comp p hBB)
  let J := fderiv ℝ R (u,y)
  have hJu : J (1,0) = (Δ (smoothedPotential μ s) y - ‖f y‖^2)/2 := by
    have h := hD'.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
    exact h.unique (potential_variance hF hK hZ hu y)
  have hJy (w:E) : J (0,w) = inner ℝ (f y) w := by
    have h := (hD'.hasFDerivAt.comp y (hasFDerivAt_prodMk_right u y)).fderiv
    have hf : f y = gradient (smoothedPotential μ s) y := meanForce_eq_gradient_smoothed hF hK hZ hs y
    have hh := ((smoothedPotential_contDiff μ hs).differentiable (by norm_num) y).hasGradientAt.hasFDerivAt.fderiv
    change fderiv ℝ (smoothedPotential μ s) y = J.comp (ContinuousLinearMap.inr ℝ ℝ E) at h
    change (J.comp (ContinuousLinearMap.inr ℝ ℝ E)) w = _
    rw [←h,hh,hf,toDual_apply_apply]
  let d := drift F X p
  let A := fun t:ℝ => p.2 + (t-p.1) • d
  have hA₀ : A p.1 = p.2 := by simp [A]
  have hA : HasDerivAt A d p.1 := by
    simpa [A] using (((hasDerivAt_id p.1).sub_const p.1).smul_const d).const_add p.2
  have hPA : HasFDerivAt (potential F X) (fderiv ℝ (potential F X) p) (p.1,A p.1) := by
    rw [hA₀]; exact hP.hasFDerivAt
  have hM := hPA.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk hA)
  have hh := (hasDerivAt_id p.1).div_const 2
  have hv : HasDerivAt (fun t:ℝ=>1-(t/2)^2) (-g) p.1 :=
    ((hh.pow 2).const_sub 1).congr_deriv (by dsimp [g]; ring)
  have hy : HasDerivAt (fun t=>X+(t/2) • A t) ((1/2:ℝ) • p.2 + g • d) p.1 :=
    ((hh.smul hA).const_add X).congr_deriv (by rw [hA₀]; dsimp [g]; abel)
  have hR₁ : HasFDerivAt R J (1-(p.1/2)^2,X+(p.1/2) • A p.1) := by
    rw [hA₀]; exact hD'.hasFDerivAt
  have hR := hR₁.comp_hasDerivAt p.1 (hv.prodMk hy)
  have hM₂ := (hA.norm_sq.div_const 2).add hR
  have hEq := hM.unique hM₂
  change mat (drift F X) (potential F X) p = _ at hEq
  rw [hEq,hA₀]
  let w := (1/2:ℝ) • p.2 + g • d
  have hdec : ((-g,w):P) = (-g) • ((1,0):P)+(0,w) := by ext <;> simp
  change (2*inner ℝ p.2 d)/2+J (-g,w)=_
  rw [hdec,map_add,map_smul,hJu,hJy]
  change (2*inner ℝ p.2 ((-1/2:ℝ) • f y))/2+
    ((-g)*((Δ (smoothedPotential μ s) y-‖f y‖^2)/2)+
      inner ℝ (f y) ((1/2:ℝ) • p.2 + g • ((-1/2:ℝ) • f y)))=_
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm p.2]
  ring


omit [DecidableEq ι] in
private theorem potential_smooth {F:E→ℝ} (hZ:Integrable (fun z=>Real.exp (-F z)) volume)
    (X:E) (p:P) (hp:(p.1/2)^2<1) (n:ℕ) : ContDiffAt ℝ n (potential F X) p := by
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let G := fun q:P => (Real.sqrt (1-(q.1/2)^2),X+(q.1/2) • q.2)
  have hG : ContDiffAt ℝ n G p := by
    have hu : ContDiffAt ℝ n (fun q:P=>1-(q.1/2)^2) p := by fun_prop
    exact (hu.sqrt (sub_pos.mpr hp).ne').prodMk (show ContDiffAt ℝ n (fun q:P=>X+(q.1/2) • q.2) p by fun_prop)
  have hP := smoothed_potential_joint_contDiffOn (gibbs F) n
  have hO : IsOpen (positiveVariance E) := isOpen_lt continuous_const continuous_fst
  have hpos : G p∈positiveVariance E := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hN : ContDiffAt ℝ n (fun q:P=>‖q.2‖^2/2) p := by
    simp only [div_eq_mul_inv]
    exact (ContDiffAt.norm_sq ℝ (show ContDiffAt ℝ n (Prod.snd : P→E) p from contDiffAt_snd)).mul contDiffAt_const
  exact hN.add ((hP.contDiffAt (hO.mem_nhds hpos)).comp p hG)

private theorem drift_div {F:E→ℝ} {K:ℝ≥0} (hF:ContDiff ℝ 1 F) (hK:LipschitzWith K (gradient F))
    (hZ:Integrable (fun z=>Real.exp (-F z)) volume) (X:E) (p:P) (hp:(p.1/2)^2<1)
    (hb:DifferentiableAt ℝ (drift F X) p) :
    let g := p.1/2
    let Φ := smoothedPotential (gibbs F) (Real.sqrt (1-g^2))
    (∑ i,di i (fun q=>drift F X q i) p) = -(g/2)*Δ Φ (X+g • p.2) := by
  intro g Φ
  let s := Real.sqrt (1-g^2)
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let f := meanForce μ F s
  let y := X+g • p.2
  let B := EuclideanSpace.basisFun ι ℝ
  have hs : 0<s := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hΦ : ContDiff ℝ 2 Φ := smoothedPotential_contDiff μ hs
  have hcoord (i:ι) : (fun w=>f w i) = directional Φ (B i) := by
    funext z
    have hfr := ((hΦ.differentiable (by norm_num) z).hasGradientAt.hasFDerivAt).fderiv
    change f z i = fderiv ℝ Φ z (B i)
    rw [hfr,toDual_apply_apply,EuclideanSpace.inner_basisFun_real,←meanForce_eq_gradient_smoothed hF hK hZ hs]
  have hterm (i:ι) : di i (fun q=>drift F X q i) p =
      -(g/2)*directional (directional Φ (B i)) (B i) y := by
    let z := p.2
    let T : E→L[ℝ]ℝ := EuclideanSpace.proj i
    let D := directional Φ (B i)
    have hD : DifferentiableAt ℝ D y :=
      (ContinuousLinearMap.apply ℝ ℝ (B i)).differentiableAt.comp y
        ((hΦ.contDiffAt.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
    let c := fun t:ℝ=> z+t • B i
    have hc : HasDerivAt c (B i) 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const (B i)).const_add z
    have hc₀ : c 0=z := by simp [c]
    have h1 : HasFDerivAt (T ∘ drift F X) (fderiv ℝ (T ∘ drift F X) p) (p.1,c 0) := by
      rw [hc₀]; exact (T.differentiableAt.comp p hb).hasFDerivAt
    have h1d := h1.comp_hasDerivAt 0 ((hasDerivAt_const 0 p.1).prodMk hc)
    have h2 : HasDerivAt (fun t=>X+g • c t) (g • B i) 0 := (hc.const_smul g).const_add X
    have h2d : HasFDerivAt D (fderiv ℝ D y) (X+g • c 0) := by rw [hc₀]; exact hD.hasFDerivAt
    have h2a := (h2d.comp_hasDerivAt 0 h2).const_mul (-1/2:ℝ)
    have he : (T ∘ drift F X) ∘ (fun t=>(p.1,c t)) = fun t => (-1/2:ℝ)*D (X+g • c t) := by
      funext t
      change (-1/2:ℝ)*(f (X+g • c t) i) = _
      rw [congrFun (hcoord i) (X+g • c t)]
    rw [he] at h1d
    have hout := h1d.unique h2a
    change fderiv ℝ (T ∘ drift F X) p (0,B i) = _ at hout
    unfold di
    rw [show basisDir i=B i by simp [basisDir,B,EuclideanSpace.basisFun_apply]]
    change fderiv ℝ (T ∘ drift F X) p (0,B i) = _
    rw [hout,map_smul]
    change (-1/2:ℝ)*(g*directional D (B i) y) = -(g/2)*directional D (B i) y
    ring
  rw [laplacian_as_sum B hΦ,Finset.mul_sum]
  exact sum_congr rfl (fun i _=>hterm i)

omit [DecidableEq ι] in
theorem actual_drift_smooth {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (p:P) (hp:(p.1/2)^2<1) (n:ℕ) :
    ContDiffAt ℝ n (drift (scaledPotential U a) X) p := by
  let G := fun q:P => (Real.sqrt (1-(q.1/2)^2),X+(q.1/2) • q.2)
  have hG : ContDiffAt ℝ n G p := by
    have hu : ContDiffAt ℝ n (fun q:P=>1-(q.1/2)^2) p := by fun_prop
    exact (hu.sqrt (sub_pos.mpr hp).ne').prodMk (show ContDiffAt ℝ n (fun q:P=>X+(q.1/2) • q.2) p by fun_prop)
  have hF := actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode n
  have hpos : G p∈Ioi (0:ℝ) ×ˢ (univ:Set E) := ⟨Real.sqrt_pos.mpr (sub_pos.mpr hp),trivial⟩
  change ContDiffAt ℝ n (fun q => (-1/2:ℝ) • (Function.uncurry (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a))) (G q)) p
  exact (show ContDiffAt ℝ n (fun _ : P => (-1/2:ℝ)) p from contDiffAt_const).smul ((hF.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hpos)).comp p hG)

/-- The normalized moving adjoint for the actual scalar Gaussian-gain root,
not a postulated continuity equation or a fixed Gaussian base law. -/
theorem actual_moving_divergence {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (p:P) (hp:(p.1/2)^2<1)
    (u:ι→P→ℝ) (hu:∀ i,ContDiffAt ℝ 2 (u i) p) :
    let F := scaledPotential U a
    let b := drift F X
    let S := fun i=>di i (potential F X)
    mat b (adj S u) p = adj S (commField b u) p := by
  intro F b S
  have hF : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt (a:ℝ) • z) by fun_prop)
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hK := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a
  have hb (q:P) (hq:(q.1/2)^2<1) := actual_drift_smooth hk ha hU hsc hLip x₀ hmode X q hq 2
  apply moving_divergence_of_continuity b _ u p (hb p hp) (potential_smooth hZ X p hp 2) hu
  have hO : IsOpen {q:P | (q.1/2)^2<1} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hO.mem_nhds hp] with q hq
  exact (phys_aux hF hK hZ X q hq).trans (drift_div hF hK hZ X q hq ((hb q hq).differentiableAt (by norm_num))).symm

/-- The weighted divergence score is the centered observation mark;
no separately assumed formula for a fitted root density. -/
theorem actual_score_coord {F:E→ℝ} {K:ℝ≥0} (hF:ContDiff ℝ 1 F) (hK:LipschitzWith K (gradient F))
    (hZ:Integrable (fun z=>Real.exp (-F z)) volume) (X:E) (p:P) (hp:(p.1/2)^2<1) (i:ι) :
    di i (potential F X) p = p.2 i + (p.1/2)*(VisitInitialLieForce.raw (meanForce (gibbs F) F) X p i) := by
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let g := p.1/2
  let s := Real.sqrt (1-g^2)
  let y := X+g • p.2
  let f := meanForce μ F s
  let e := basisDir i
  have he : e = EuclideanSpace.basisFun ι ℝ i := by simp [e,basisDir,EuclideanSpace.basisFun_apply]
  let c := fun t:ℝ=>p.2+t • e
  have hc : HasDerivAt c e 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add p.2
  have hc₀ : c 0=p.2 := by simp [c]
  have h1 : HasFDerivAt (potential F X) (fderiv ℝ (potential F X) p) (p.1,c 0) := by
    rw [hc₀]; exact ((potential_smooth hZ X p hp 1).differentiableAt one_ne_zero).hasFDerivAt
  have h1d := h1.comp_hasDerivAt 0 ((hasDerivAt_const 0 p.1).prodMk hc)
  have hs : 0<s := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hP : HasGradientAt (smoothedPotential μ s) (f y) (X+g • c 0) := by
    rw [hc₀]; change HasGradientAt _ (f y) y
    rw [show f y = gradient (smoothedPotential μ s) y from meanForce_eq_gradient_smoothed hF hK hZ hs y]
    exact ((smoothedPotential_contDiff μ hs).differentiable (by norm_num) y).hasGradientAt
  have hh := hP.hasFDerivAt.comp_hasDerivAt 0 ((hc.const_smul g).const_add X)
  have h2 := (hc.norm_sq.div_const 2).add hh
  have hEq := h1d.unique h2
  change di i (potential F X) p = _ at hEq
  rw [hEq,hc₀,toDual_apply_apply,real_inner_smul_right,he,
    EuclideanSpace.inner_basisFun_real,EuclideanSpace.inner_basisFun_real]
  change (2*p.2 i)/2 + g*f y i=p.2 i+g*f y i
  ring

end
end ColdStartV13.VisitInitialObservationPotential
