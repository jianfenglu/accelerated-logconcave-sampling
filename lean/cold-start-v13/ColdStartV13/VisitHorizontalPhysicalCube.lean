import ColdStartV13.VisitHorizontalConditionedPrice
import ColdStartV13.VisitFreshOrderedLaw
namespace ColdStartV13.VisitHorizontalPhysicalCube
open MeasureTheory ProbabilityTheory Real Set Filter InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.VisitLocalHorizontalJets ColdStartV13.VisitLocalHorizontalPrice ColdStartV13.GainActualForwardClock
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar ColdStartV13.VisitShift ColdStartV13.VisitGrid
open ColdStartV13.VisitFreshOrderedLaw ColdStartV13.VisitHorizontalJointPrice ColdStartV13.VisitHorizontalConditionedPrice
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "P"=>ℝ×E
def readJet (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (r:ℝ) (x:E) (θ:ℝ) (z:E×E) (n:ℕ) (t:ℝ):E:=
  hjet f (GainAngleRead.shiftedCenter A r x z.2 θ) r θ n (t,orderedRead A r x z.1 z.2 t θ)
omit [DecidableEq ι] in
theorem readJet_zero (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (r:ℝ) (x:E) (θ:ℝ) (z:E×E) (t:ℝ):
    readJet A f r x θ z 0 t=orderedForce A f r x z.1 z.2 t θ:=rfl
omit [DecidableEq ι] in
theorem readJet_step {A:ℝ→ℝ→E→E→E} {f:ℝ→E→E}
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ)) {r:ℝ} (hr:0<r) (x:E) (θ:ℝ) (z:E×E) (n:ℕ) (t:ℝ)
    (ht:0<1-t^2-θ^2) (hd:∀ y w,HasDerivAt (fun v=>A v θ y w)
      ((-r) • f (r*sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t):
    HasDerivAt (readJet A f r x θ z n) (readJet A f r x θ z (n+1) t) t:=by
  let y:=GainAngleRead.shiftedCenter A r x z.2 θ
  let O:={p:E×P|0<1-p.2.1^2-θ^2}
  let q:P:=(t,A t θ y z.1)
  have hO:IsOpen O:=isOpen_lt continuous_const (show Continuous (fun p:E×P=>1-p.2.1^2-θ^2) by fun_prop)
  have hq:(y,q)∈O:=ht
  have H:=((joint_smooth hf hr θ n).contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  have hpart:DifferentiableAt ℝ (hjet f y r θ n) q:=H.comp q (hasFDerivAt_prodMk_right (𝕜:=ℝ) y q).differentiableAt
  exact hpart.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hd y z.1))

def energyCap (d:ℕ) (a r t θ:ℝ):ℝ:=
  let h:=sqrt (1-θ^2)
  let ρ:=r*h
  let g:=t/h
  let w:=sqrt (1-g^2)
  ((2/h)^2*ρ⁻¹)^2*(if t=0 then 8*(a*ρ^2)^2 else rowCap (a*ρ^2) g w)*(d:ℝ)

set_option maxHeartbeats 600000 in
/-- The same physical angle family and its genuine autonomous Gaussian-
preserving orbit satisfy, simultaneously across the entire closed
scheduled cube, the exact pair law, every horizontal time derivative
identity, and the order-two horizontal derivative mean-square price. -/
theorem actual {U:E→ℝ} {κ:ℝ} {a:ℝ≥0} {r R L:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ p q,‖fderiv ℝ U p-fderiv ℝ U q‖≤‖p-q‖) (x₀:E) (hmode:∀ x,U x₀≤U x)
    (hR:0<R) (hR1:R≤1/2) (hL:32≤L) (p:ℕ) (c:ℝ):
    let s:=endpoint R
    let F:=scaledPotential U a
    let μ:=gibbs F
    let f:=meanForce μ F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    ∃ A:ℝ→ℝ→E→E→E,(∀ θ y w,A 0 θ y w=w) ∧ ∀ x:E, ∃ φ:E≃E,(∀ w,φ w=A s 0 x w) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>A s 0 y w) x))
      let V:=fun z:E×E=>c • (M z.1 z.2,f r x-axisForce μ F r x s (φ z.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧ ∀ u∈Icc (0:ℝ) 1,
        MeasurePreserving (Ψ u) Γ Γ ∧ (∀ z,HasDerivAt (fun v=>Ψ v z) (V (Ψ u z)) u) ∧
        ∀ v∈Icc (0:ℝ) 1, ∀ z∈Icc (0:ℝ) 1,
        let t:=time p R v
        let θ:=tilt R L z
        let S:=fun w n t'=>readJet A f r x θ (Ψ u w) n t'
        Γ.map (pairRead A r x t θ ∘ Ψ u)=(pairObservationJoint μ x r t θ).fst ∧
        (∀ w n,HasDerivAt (S w n) (S w (n+1) t) t) ∧
        MemLp (fun w=>S w 2 t) 2 Γ ∧ (∫ w,‖S w 2 t‖^2 ∂Γ)≤energyCap (Fintype.card ι) a r t θ:=by
  intro s F μ f Γ
  obtain ⟨A,hA0,hAC,hDt,hX⟩:=VisitFreshOrderedLaw.actual hk (show 0<(a:ℝ) from ha) hr hr1 hU hsc hLip x₀ hmode hR hR1 hL p c
  refine ⟨A,hA0,fun x=>?_⟩
  obtain ⟨φ,hφ,Ψ,hΨ0,hΨ⟩:=hX x
  refine ⟨φ,hφ,?_⟩
  intro M V
  refine ⟨Ψ,hΨ0,fun u hu=>⟨(hΨ u hu).1,(hΨ u hu).2.1,?_⟩⟩
  intro v hv z hz t θ S
  refine ⟨((hΨ u hu).2.2 v hv z hz).2,?_⟩
  obtain ⟨hs,hs1,_⟩:=local_clock_gain hR hR1
  change 0<s at hs
  change s<1 at hs1
  let e:=(1-s)/16
  let b:=(s+1)/2
  have hb:s<b:=by dsimp [b];linarith
  have hb0:0<b:=hs.trans hb
  have ht:t∈Icc 0 s:=time_bounds p R hv.1 hv.2
  have hss:s^2=1-R^2:=by
    apply sq_sqrt
    nlinarith [mul_nonneg hR.le (show 0≤1-R by linarith)]
  have hRs:R^2≤2*(1-s):=by nlinarith [sq_nonneg (1-s)]
  have hLp:0<L:=by linarith
  have hθ:|θ|≤e:=(tilt_abs hLp hz.1 hz.2).trans (by
    apply (div_le_iff₀ hLp).2
    change R^2≤(1-s)/16*L
    nlinarith only [hRs,mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr hL)])
  have hθb:|θ|<b:=hθ.trans_lt (by dsimp [e,b];linarith)
  have htI:t∈Ioo (-b) b:=⟨(neg_lt_zero.mpr hb0).trans_le ht.1,ht.2.trans_lt hb⟩
  have hθI:θ∈Ioo (-b) b:=abs_lt.mp hθb
  let h:=sqrt (1-θ^2)
  have hsmall:|θ|≤1-s:=hθ.trans (by dsimp [e];linarith)
  have hsq:θ^2≤(1-s)^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg θ) (sub_nonneg.mpr hs1.le)).2 hsmall
  have hsquare:s^2<1-θ^2:=by nlinarith only [hsq,mul_pos hs (sub_pos.mpr hs1)]
  have hsh:s<h:=lt_sqrt_of_sq_lt hsquare
  have hh:0<h:=hs.trans hsh
  have hh1:h≤1:=sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))
  have hsθ:h^2+θ^2=1:=by dsimp [h];rw [sq_sqrt ((sq_nonneg s).trans hsquare.le)];ring
  have htpos:0<1-t^2-θ^2:=by nlinarith only [hsquare,(sq_le_sq₀ ht.1 hs.le).2 ht.2]
  have hfs:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ):=
    contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
  refine ⟨fun w n=>readJet_step hfs hr x θ (Ψ u w) n t htpos (hDt t htI θ hθ),?_⟩
  let Q:=fun (y:E×E) t'=>A t' θ y.1 y.2
  let Y:=fun w=>GainAngleRead.shiftedCenter A r x w θ
  have hQ (y:E×E):Q y 0=y.2 ∧ ∀ t'∈Icc 0 s,HasDerivWithinAt (Q y)
      ((-r) • horizontal f y.1 r θ (t',Q y t')) (Icc 0 s) t':=by
    refine ⟨hA0 θ _ _,fun t' ht'=>?_⟩
    exact (hDt t' ⟨(neg_lt_zero.mpr hb0).trans_le ht'.1,ht'.2.trans_lt hb⟩ θ hθ y.1 y.2).hasDerivWithinAt
  have hpart (e' θ':ℝ) (he:e'∈Ioo (-b) b):ContDiff ℝ 1 (fun y:E×E=>A e' θ' y.1 y.2):=by
    rw [←contDiffOn_univ]
    have H:ContDiff ℝ 1 (fun y:E×E=>(e',θ',y.1,y.2):E×E→AngleState E):=by fun_prop
    exact hAC.comp H.contDiffOn (fun _ _=>⟨he,mem_univ _⟩)
  have hqm:Measurable (fun y=>Q y t):=(hpart t θ htI).continuous.measurable
  have hA:Measurable (fun w:E=>A θ 0 x w):=(hpart θ 0 hθI).continuous.measurable.comp
    ((measurable_const (a:=x)).prodMk measurable_id)
  have hY:Measurable Y:=(measurable_const (a:=x)).add (hA.const_smul (r*θ))
  exact same_pair hk ha hU hsc hLip x₀ hmode hr hr1 hh hh1 hsθ hs hsh Q hQ t ht hqm Y hY (Ψ u) (hΨ u hu).1
end
end ColdStartV13.VisitHorizontalPhysicalCube
#print axioms ColdStartV13.VisitHorizontalPhysicalCube.readJet_step
#print axioms ColdStartV13.VisitHorizontalPhysicalCube.actual
