import ColdStartV13.VisitGaussianOffTreePostfit
import ColdStartV13.VisitGaussianInteriorTrueForce
import ColdStartV13.VisitFreshScalarLaw
import ColdStartV13.VisitMeanForceZeroGainBayes

namespace ColdStartV13.VisitMeanForceZeroGainLocalPrice
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar ColdStartV13.VisitShift
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOrderedCubeTable ColdStartV13.QuadratureTensor
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.ImplicitRowVolterra ColdStartV13.SignedAngularVelocityGaussian
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}

private theorem valid_path (C : Data d) (i : Clock C.p) (path : List (Clock C.p))
    (hh : 2*path.length+2≤C.k) :
    Valid C (radius C.q i path) (C.q^2) (1/2) := by
  have h90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨_,hq,hq₂,_,_,_,_⟩ :=
    ColdStartV13.ComparisonTableBounds.scheduled_row_inputs h90 C.k16 rfl C.cut
  have hq₁ : C.q≤1 := hq₂.trans (by norm_num)
  have hrr : 1/2≤rootRadius C.p i := by
    have hn := node_mem_unitInterval ((2^C.p)^2) i
    unfold rootRadius
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hn.1 (sub_nonneg.mpr hn.2)]
  have hqQ : C.q^2≤1/2 := (pow_le_pow_left₀ hq.le hq₂ 2).trans (by norm_num)
  have hqR : C.q^2≤rootRadius C.p i := hqQ.trans hrr
  have hRad : C.q^C.k≤radius C.q i path := by
    calc
      C.q^C.k≤C.q^(2*path.length+2) := pow_le_pow_of_le_one hq.le hq₁ hh
      _=C.q^2*(C.q^2)^path.length := by rw [pow_add,pow_mul,mul_comm]
      _≤_ := mul_le_mul_of_nonneg_right hqR (by positivity)
  have hR := radius_bounds C.frame.q_pos C.frame.q_ceil i path
  have hS : 1≤(C.q^16)⁻¹ := by
    have hq' : 0<C.q := hq
    have hq16 : C.q^16≤1 := pow_le_one₀ (n:=16) hq'.le hq₁
    simpa only [one_div,inv_one] using one_div_le_one_div_of_le (pow_pos hq' 16) hq16
  exact ⟨hRad,hR.2,le_rfl,
    (mul_le_mul_of_nonneg_right hR.2 (by norm_num)).trans (by linarith), le_rfl,C.frame.q_ceil⟩

private theorem seed_cost {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (L T : Z→V (Fin d)) (hL : Measurable L) (hT : Measurable T) (a : ℝ)
    (hc : let D := fun z=>L z-T z; MemLp D 2 μ ∧ rms μ D≤a) :
    (∫⁻ z : V (Fin d)×V (Fin d), ENNReal.ofReal (‖z.1-z.2‖^2) ∂μ.map (fun z=>(L z,T z)))
      ≤ ENNReal.ofReal (a^2) := by
  let D : Z→V (Fin d) := fun z=>L z-T z
  obtain ⟨hD,hE⟩ : MemLp D 2 μ ∧ rms μ D≤a := hc
  have hI := (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  have hh := hD.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have ha : 0≤∫ z, ‖D z‖^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  have hEq : rms μ D=Real.sqrt (∫z,‖D z‖^2 ∂μ) := by
    rw [rms,hh]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),
      Real.sqrt_eq_rpow,one_div]
  rw [hEq] at hE
  have hN := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
  rw [Real.sq_sqrt ha] at hN
  rw [lintegral_map (by fun_prop) (hL.prodMk hT)]
  change (∫⁻ z, ENNReal.ofReal (‖D z‖^2) ∂μ)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z=>sq_nonneg ‖D z‖))]
  exact ENNReal.ofReal_le_ofReal hN

/-- Genuine one-step static fitted-center coupling, for the physical
q² and δ=1/2 branch, at the actual entering center and child. -/
theorem actual (target : ℕ) : ∃ Amin : ℕ,
    ∀ {dim : ℕ} (C : Data dim), Amin≤C.A →
      ∀ (i j : Clock C.p) (path : List (Clock C.p)), 2*path.length+2≤C.k →
      ∀ x : V (Fin dim),
      let Vd := V (Fin dim)
      let r := radius C.q i path
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i path
      let G := endpoint (C.q^2)
      let ρ := gibbs (scaledPotential C.U C.a)
      ∃ J : Measure (Vd×Vd),
        J.fst=((stdGaussian Vd).prod (stdGaussian Vd)).map
          (fun z=>C.frame.localSolve r hr.1 hr.2 x z.1 z.2 (outIndex j)) ∧
        J.snd=HeatEquation.posterior (HeatTail.heatLaw ρ ((r*C.q^2)^2)) ((r*G)^2) x ∧
        (∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖^2) ∂J)≤ENNReal.ofReal (((base C)⁻¹^target)^2) := by
  obtain ⟨Amin,hFits⟩ := VisitGaussianOffTreePostfit.actual target
  refine ⟨Amin,?_⟩
  intro d C hA i j path hh x Vd r hr G ρ
  let Z := Vd×Vd
  let Γ := (stdGaussian Vd).prod (stdGaussian Vd)
  let h := valid_path C i path hh
  let R := C.q^2
  let F := scaledPotential C.U C.a
  obtain ⟨A,φ,Ψ,hGenuine,_,H⟩ := hFits C hA h
  obtain ⟨Y,Q,hY,hQ,hPrice,_,_⟩ := H x
  let j₀ := outIndex j
  let u := node ((2^C.p)^2) j
  let e : UnitInterval := ⟨1,by norm_num⟩
  have hu : u∈Icc (0:ℝ) 1 := node_mem_unitInterval ((2^C.p)^2) j
  have hpm : MeasurePreserving (Ψ x u) Γ Γ := ((hGenuine.2.2.2 x).2 u hu).1
  have hR : 0<R := sq_pos_of_pos C.frame.q_pos
  obtain ⟨hG₀,hG₁,hGSq⟩ := local_clock_gain hR h.ratio_hi
  have hG : 0<G := hG₀
  have hG1 : G<1 := hG₁
  have hd : G^2+(0:ℝ)^2<1 := by
    have h' : G^2<1 := by nlinarith [mul_pos (sub_pos.mpr hG1) (show 0<1+G by linarith)]
    simpa using h'
  let b := (G+1)/2
  have hGb : G<b := by dsimp [b];linarith
  have hb : 0<b := hG.trans hGb
  have hθ : |(0:ℝ)|<b := by simpa using hb
  have hAngle : ∀ v∈Ioo (-b) b,∀ θ,θ=0 ∨ θ=(0:ℝ)→∀ y w,
      HasDerivAt (fun t=>A t θ y w)
        ((-r) • meanForce ρ F (r*Real.sqrt (1-v^2-θ^2)) (y+(r*v) • A v θ y w)) v := by
    intro v hv θ hθ' y w
    have eθ : θ=0 := hθ'.elim id id
    have hθ₀ : 0≤(1-G)/16 := div_nonneg (sub_nonneg.mpr hG1.le) (by norm_num)
    exact hGenuine.2.1 v hv θ (by simpa only [eθ,abs_zero] using hθ₀) y w
  have hC : ∀ z:Z, table Y r x (Ψ x) j₀ z=x+(r*G) • A G 0 x (Ψ x u z).1 := by
    intro z
    have z₁ := hY j₀ (packed (r⁻¹ • x) (Ψ x u z).1 (Ψ x u z).2)
    have z₂ := hQ j₀ (packed (r⁻¹ • x) (Ψ x u z).1 (Ψ x u z).2)
    obtain ⟨h0,h1⟩ := out_coords C.p1 j (C.q^2) C.L
    change tAt C.p (C.q^2) (outIndex j)=G at h0
    simp only [j₀,h0,h1] at z₁ z₂
    have hh' := (VisitGaussianInteriorTrueForce.center C.hk C.pars.1 hr.1 hr.2 hG.le hGb hθ
      C.hU C.hsc C.hlip C.x₀ C.hmode hd x (Ψ x u z).1 (Ψ x u z).2
      A hGenuine.1 hAngle _ _ z₁ z₂).1
    change Y (outIndex j) (packed (r⁻¹ • x) (Ψ x u z).1 (Ψ x u z).2) e = _
    simpa only [orderedRead,GainAngleRead.shiftedCenter,mul_zero,zero_smul,add_zero] using hh'
  let S := fun (p:Vd×Vd) (v:ℝ)=>A v 0 p.1 p.2
  have hs (p:Vd×Vd) : S p 0=p.2 ∧
      ∀ v∈Icc (0:ℝ) G,HasDerivWithinAt (S p)
        (-r • axisForce ρ F r p.1 v (S p v)) (Icc 0 G) v := by
    refine ⟨hGenuine.1 0 p.1 p.2,?_⟩
    intro v hv
    have hm : v∈Ioo (-b) b := ⟨by linarith only [hv.1,hb],hv.2.trans_lt hGb⟩
    have Hv := (hAngle v hm 0 (Or.inl rfl) p.1 p.2).hasDerivWithinAt (s:=Icc 0 G)
    simpa only [axisForce,S,zero_pow (by decide:2≠0),sub_zero] using Hv
  obtain ⟨hSM,hSL⟩ := VisitFreshScalarLaw.any_axis C.hk C.pars.1 hr.1 hr.2
    C.hU C.hsc C.hlip C.x₀ C.hmode hG hG1 S hs x G (right_mem_Icc.2 hG.le)
  let L := fun z:Z=> C.frame.localSolve r hr.1 hr.2 x z.1 z.2 j₀
  let T := table Y r x (Ψ x) j₀
  have hL (z:Z) : L z=fit C h x z j₀ := by
    let V := C.frame.localSolve r hr.1 hr.2 x z.1 z.2
    let B := VisitCoefficients.coefficient C.p r (1/2) (C.q^2) C.L
    let f := nodeForce C r (C.q^2)
    have hres : ImplicitRowMap.residual B f V=rhs C r (C.q^2) x z := by
      apply sub_eq_iff_eq_add.mpr
      funext k
      exact C.frame.localSolve_eq r hr.1 hr.2 x z.1 z.2 k
    have hSol := ImplicitRowMap.solve_residual B f (force_lip C h) (budget C h).1 (contracts C h) V
    rw [hres] at hSol
    exact congrFun hSol.symm j₀
  have hLM : Measurable L := by
    obtain ⟨_,hRhs⟩ := rhs_lip C r R x
    have hSol := ColdStartV13.ComparisonImpulseGrowth.solve_lipschitz _ _ (force_lip C h) (budget C h).1 (contracts C h)
    have hf := (Frame.pi_eval_lipschitz j₀).comp (hSol.comp hRhs)
    rw [show L=(fun z=>fit C h x z j₀) from funext hL]
    exact hf.continuous.measurable
  let B := GaussianObservation.shiftedCenter x r G
  have hB : Measurable B := by unfold B GaussianObservation.shiftedCenter; fun_prop
  have hT : T=B ∘ (fun z=>S (x,z) G) ∘ (Prod.fst ∘ Ψ x u) := funext hC
  have hTM : Measurable T := by
    rw [hT]
    exact hB.comp (hSM.comp (measurable_fst.comp hpm.measurable))
  have hρ : IsProbabilityMeasure ρ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let _ : IsProbabilityMeasure ρ := hρ
  have hRG : R^2+G^2=1 := by
    have hR₂ : R≤1/2 := h.ratio_hi
    change R^2+(Real.sqrt (1-R^2))^2=1
    rw [Real.sq_sqrt (by nlinarith only [hR₂, hR, mul_nonneg hR.le (sub_nonneg.mpr hR₂)])]
    ring
  have hRad : Real.sqrt (1-G^2)=R := hGSq
  have hTL : Γ.map T=HeatEquation.posterior (HeatTail.heatLaw ρ ((r*R)^2)) ((r*G)^2) x := by
    rw [hT,←Measure.map_map hB (hSM.comp (measurable_fst.comp hpm.measurable)),
      ←Measure.map_map hSM (measurable_fst.comp hpm.measurable),
      ←Measure.map_map measurable_fst hpm.measurable,hpm.map_eq,Measure.map_fst_prod,
      measure_univ,one_smul,hSL,hRad]
    exact VisitMeanForceZeroGainBayes.center_marginal ρ x hr.1 hG hR hRG
  let H := Γ.map (fun z=>(L z,T z))
  have hHM : Measurable (fun z=>(L z,T z)) := hLM.prodMk hTM
  refine ⟨H,?_,?_,?_⟩
  · change (Γ.map (fun z=>(L z,T z))).map Prod.fst=Γ.map L
    exact Measure.map_map measurable_fst hHM
  · change (Γ.map (fun z=>(L z,T z))).map Prod.snd=_
    exact (Measure.map_map measurable_snd hHM).trans hTL
  · let Dfit : Z→Vd := fun z=>fit C h x z j₀-T z
    have hh : MemLp Dfit 2 Γ ∧ rms Γ Dfit≤(base C)⁻¹^target := (hPrice j₀).1
    have he : (fun z : Z=>L z-T z)=Dfit := funext (fun z=>congrArg (fun a=>a-T z) (hL z))
    exact seed_cost Γ L T hLM hTM ((base C)⁻¹^target) (by rw [he]; exact hh)
end
end ColdStartV13.VisitMeanForceZeroGainLocalPrice
#print axioms ColdStartV13.VisitMeanForceZeroGainLocalPrice.actual
