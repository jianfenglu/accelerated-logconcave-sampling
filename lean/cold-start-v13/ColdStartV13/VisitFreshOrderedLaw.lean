import ColdStartV13.VisitFreshQuantAngle
import ColdStartV13.VisitFreshSkewOrbit
import ColdStartV13.GainActualForwardClock
import ColdStartV13.OrderedGainLaw
import ColdStartV13.VisitGrid
namespace ColdStartV13.VisitFreshOrderedLaw
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GainActualForwardClock ColdStartV13.GainForwardClock ColdStartV13.GainAngleFlow
open ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar ColdStartV13.OrderedGainLaw
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def pairRead (A : ℝ→ℝ→E→E→E) (r : ℝ) (x : E) (t θ : ℝ) (z : E×E) : E×E :=
  (orderedRead A r x z.1 z.2 t θ,A θ 0 x z.2)

/-- The same angle family and same autonomous physical orbit work on the
entire scheduled cube of horizontal, vertical and skew clocks. Angles are
not restricted to an unspecified neighborhood of zero. -/
theorem actual {U : E→ℝ} {κ a r R L : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (hR : 0<R) (hR1 : R≤1/2) (hL : 32≤L) (p : ℕ) (c : ℝ) :
    let s := endpoint R
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    let e := (1-s)/16
    let b := (s+1)/2
    ∃ A : ℝ→ℝ→E→E→E, (∀ θ y w, A 0 θ y w=w) ∧
      ContDiffOn ℝ 1 (fun z : AngleState E=>A z.1 z.2.1 z.2.2.1 z.2.2.2) (Ioo (-b) b ×ˢ univ) ∧
      (∀ v∈Ioo (-b) b, ∀ θ, |θ|≤e→∀ y w,HasDerivAt (fun t=>A t θ y w)
        (-r • f (r*sqrt (1-v^2-θ^2)) (y+(r*v) • A v θ y w)) v) ∧
      ∀ x : E, ∃ φ : E≃E, (∀ w,φ w=A s 0 x w) ∧
        let M := fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>A s 0 y w) x))
        let Q := fun w=>axisForce μ F r x s (φ w)
        let V := fun z : E×E=>c • (M z.1 z.2,f r x-Q z.1)
        ∃ Ψ : ℝ→(E×E)→E×E, (∀ z, Ψ 0 z=z) ∧ ∀ u∈Icc (0:ℝ) 1,
          MeasurePreserving (Ψ u) Γ Γ ∧ (∀ z,HasDerivAt (fun v=>Ψ v z) (V (Ψ u z)) u) ∧
          ∀ v∈Icc (0:ℝ) 1, ∀ z∈Icc (0:ℝ) 1,
            let t := time p R v
            let θ := tilt R L z
            let T := pairRead A r x t θ ∘ Ψ u
            Measurable T ∧ Γ.map T=(pairObservationJoint μ x r t θ).fst := by
  intro s F μ f Γ e b
  obtain ⟨hs,hs1,_⟩ := local_clock_gain hR hR1
  change 0<s at hs
  change s<1 at hs1
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (b' : ℝ) (hb' : 0<b') (hb1 : b'≤r) : LipschitzWith K (f b') :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode b' hb' (hb1.trans hr1)
  obtain ⟨e',b',he',hb',he,hb,A,hAC,hA0,_,hPos,hDt⟩ :=
    VisitFreshQuantAngle.same_explicit_tube hr hs hs1 f (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1) K hK
  subst e'
  subst b'
  refine ⟨A,hA0,hAC,hDt,?_⟩
  intro x
  obtain ⟨S,φ,hφ,hS,_,_,_,Ψ,hΨ0,_,hΨ⟩ :=
    VisitFreshSkewOrbit.physical_orbit hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x c
  let A₀ := fun (v : E×E) (t : ℝ)=>A t 0 v.1 v.2
  have hz : |(0:ℝ)|≤e := by simpa using he.le
  have hAA (v : E×E) : A₀ v 0=v.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A₀ v)
      (-r • f (r*sqrt (1-t^2)) (v.1+(r*t) • A₀ v t)) (Icc 0 s) t := by
    refine ⟨hA0 0 _ _,fun t ht=>?_⟩
    have hh := hDt t ⟨by linarith [ht.1],ht.2.trans_lt hb⟩ 0 hz v.1 v.2
    simpa only [A₀,zero_pow (by decide : (2:ℕ)≠0),sub_zero] using hh.hasDerivWithinAt (s:=Icc 0 s)
  have hag (v : E×E) := axis_paths_agree S A₀ f hr hs hs1 K hK hS hAA v s (right_mem_Icc.mpr hs.le)
  refine ⟨φ,fun w=>(hφ w).trans (hag (x,w)),?_⟩
  intro M Q V
  refine ⟨Ψ,hΨ0,fun u hu=>?_⟩
  have hpres : MeasurePreserving (Ψ u) Γ Γ := ⟨(hΨ u hu).2.1.continuous.measurable,(hΨ u hu).1⟩
  refine ⟨hpres,?_,?_⟩
  · intro z
    have h := ((hΨ u hu).2.2 z).1
    have heq (w : E) : (fun y=>S (y,w) s)=fun y=>A s 0 y w := funext (fun y=>hag (y,w))
    simpa only [V,M,Q,f,heq] using h
  · intro v hv z hz' t θ T
    have ht : t∈Icc 0 s := time_bounds p R hv.1 hv.2
    have hss : s^2=1-R^2 := by
      apply Real.sq_sqrt
      nlinarith [mul_nonneg hR.le (show 0≤1-R by linarith)]
    have hRs : R^2≤2*(1-s) := by nlinarith [sq_nonneg (1-s)]
    have hLp : 0<L := by linarith
    have hθ : |θ|≤e := (tilt_abs hLp hz'.1 hz'.2).trans (by
      apply (div_le_iff₀ hLp).2
      change R^2≤(1-s)/16*L
      nlinarith only [hRs,mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr hL)])
    have heb : e<b := by dsimp [e,b];linarith
    have hθb := hθ.trans_lt heb
    have hb0 : 0<b := hs.trans hb
    have htI : t∈Ioo (-b) b := ⟨(neg_lt_zero.mpr hb0).trans_le ht.1,ht.2.trans_lt hb⟩
    have hθI : θ∈Ioo (-b) b := abs_lt.mp hθb
    have hpart {t' θ' : ℝ} (ht' : t'∈Ioo (-b) b) : ContDiff ℝ 1 (fun y : E×E=>A t' θ' y.1 y.2) := by
      rw [← contDiffOn_univ]
      have h : ContDiff ℝ 1 (fun y : E×E=>(t',θ',y.1,y.2) : E×E→AngleState E) := by fun_prop
      exact hAC.comp h.contDiffOn (fun _ _=>⟨ht',mem_univ _⟩)
    have hG : Measurable (fun y : E×E=>A θ 0 x y.2) :=
      (hpart (θ':=0) hθI).continuous.measurable.comp (measurable_const.prodMk measurable_snd)
    have hctr : Measurable (fun y : E×E=> x+(r*θ) • A θ 0 x y.2) :=
      measurable_const.add (hG.const_smul _)
    have hW : Measurable (fun y : E×E=>orderedRead A r x y.1 y.2 t θ) :=
      (hpart (θ':=θ) htI).continuous.measurable.comp (hctr.prodMk measurable_fst)
    have hread : Measurable (pairRead A r x t θ) := hW.prodMk hG
    have hpair := v13_ordered_gain_law hk ha hr hr1 hU hsc hLip x₀ hmode hs hb he x A hA0 hAC hPos hDt θ t hθ hθb ht
    refine ⟨hread.comp hpres.measurable,?_⟩
    change Γ.map ((pairRead A r x t θ) ∘ Ψ u)=_
    rw [← Measure.map_map hread hpres.measurable,hpres.map_eq]
    exact hpair
#print axioms actual
end
end ColdStartV13.VisitFreshOrderedLaw
