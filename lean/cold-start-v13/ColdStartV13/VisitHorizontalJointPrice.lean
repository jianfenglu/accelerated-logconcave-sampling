import ColdStartV13.VisitHorizontalGaussianRead
namespace ColdStartV13.VisitHorizontalJointPrice
open MeasureTheory ProbabilityTheory Real Set Filter InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.VisitLocalHorizontalJets ColdStartV13.VisitLocalHorizontalPrice ColdStartV13.GainActualForwardClock
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "P"=>ℝ×E
omit [DecidableEq ι] in
theorem joint_smooth {f:ℝ→E→E} (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ))
    {r:ℝ} (hr:0<r) (θ:ℝ) (n:ℕ):
    ContDiffOn ℝ ∞ (fun z:E×P=>hjet f z.1 r θ n z.2) {z|0<1-z.2.1^2-θ^2}:=by
  let O:= {z:E×P|0<1-z.2.1^2-θ^2}
  have hscalar:ContDiff ℝ ∞ (fun z:E×P=>1-z.2.1^2-θ^2):=by fun_prop
  have hO:IsOpen O:=isOpen_lt continuous_const hscalar.continuous
  have hw:=hscalar.contDiffOn.sqrt (s:=O) (fun z hz=>(show 0<1-z.2.1^2-θ^2 from hz).ne')
  have hC: ContDiff ℝ ∞ (fun z:E×P=>z.1+(r*z.2.1) • z.2.2):=by fun_prop
  have hT:ContDiffOn ℝ ∞ (fun z:E×P=>(r*sqrt (1-z.2.1^2-θ^2),z.1+(r*z.2.1) • z.2.2)) O:=
    (contDiffOn_const.mul hw).prodMk hC.contDiffOn
  have hF:ContDiffOn ℝ ∞ (fun z:E×P=>horizontal f z.1 r θ z.2) O:=
    hf.comp hT (fun _ hz=>⟨mul_pos hr (sqrt_pos.mpr hz),mem_univ _⟩)
  induction n with
  | zero=> exact hF
  | succ n ih=>
    let H:=fun z:E×P=>hjet f z.1 r θ n z.2
    have hH:ContDiffOn ℝ ∞ H O:=ih
    have hVel:ContDiffOn ℝ ∞ (fun z:E×P=>((0:E),horizontalVel f z.1 r θ z.2)) O:=
      contDiffOn_const.prodMk (contDiffOn_const.prodMk ((contDiffOn_const (c:=(-r:ℝ))).smul hF))
    apply ((hH.fderiv_of_isOpen hO (by simp)).clm_apply hVel).congr
    intro z hz
    have HD:HasFDerivAt H (fderiv ℝ H (z.1,z.2)) (z.1,z.2):=((hH.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hP:= (HD.comp z.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)).fderiv
    change fderiv ℝ (fun p=>H (z.1,p)) z.2 (horizontalVel f z.1 r θ z.2)=_
    exact congrArg (fun A:P→L[ℝ]E=>A (horizontalVel f z.1 r θ z.2)) hP

omit [DecidableEq ι] in
theorem joint_continuous {f:ℝ→E→E} (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ))
    {r:ℝ} (hr:0<r) (θ t:ℝ) (ht:0<1-t^2-θ^2) (n:ℕ):
    Continuous (fun z:E×E=>hjet f z.1 r θ n (t,z.2)):=by
  rw [←continuousOn_univ]
  have hc:Continuous (fun z:E×E=>(z.1,(t,z.2))) := by fun_prop
  exact (joint_smooth hf hr θ n).continuousOn.comp hc.continuousOn (fun _ _=>ht)

omit [DecidableEq ι] in
theorem product_price (J:E×E→ℝ) (hJ:Measurable J) (C:ℝ) (h:∀ y,MemLp (fun x=>J (x,y)) 2 (stdGaussian E) ∧
    (∫ x,(J (x,y))^2 ∂stdGaussian E)≤C):
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    MemLp J 2 Γ ∧ (∫ z,(J z)^2 ∂Γ)≤C:=by
  intro Γ
  let γ:=stdGaussian E
  let S:=fun z:E×E=>(J z)^2
  have hS:StronglyMeasurable S:=(hJ.pow_const 2).stronglyMeasurable
  have hnn (z:E×E):0≤S z:=sq_nonneg _
  have hI:Integrable S Γ:=by
    apply (integrable_prod_iff' hS.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun y=>(h y).1.integrable_sq),?_⟩
    apply (integrable_const C).mono' (hS.norm.integral_prod_left'.aestronglyMeasurable)
    refine ae_of_all _ (fun y=>?_ )
    simp only [Real.norm_of_nonneg (hnn _)]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _=>hnn _))]
    exact (h y).2
  refine ⟨(memLp_two_iff_integrable_sq hJ.aestronglyMeasurable).2 hI,?_⟩
  change (∫ z,S z ∂Γ)≤C
  rw [integral_prod_symm S hI]
  calc _ ≤ ∫ _,C ∂γ := integral_mono hI.integral_prod_right (integrable_const C) (fun y=>(h y).2)
       _ = C := by simp [γ]


end
end ColdStartV13.VisitHorizontalJointPrice
#print axioms ColdStartV13.VisitHorizontalJointPrice.joint_smooth
#print axioms ColdStartV13.VisitHorizontalJointPrice.product_price
