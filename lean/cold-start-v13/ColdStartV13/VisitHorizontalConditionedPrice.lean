import ColdStartV13.VisitHorizontalJointPrice
namespace ColdStartV13.VisitHorizontalConditionedPrice
open MeasureTheory ProbabilityTheory Real Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.VisitLocalHorizontalJets ColdStartV13.VisitLocalHorizontalPrice ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitHorizontalJointPrice
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
omit [DecidableEq ι] in
private theorem fiber_vec (J:E→E) (hJ:Measurable J) (C:ℝ) (h:∀ k:ι,MemLp (fun x=>J x k) 2 (stdGaussian E) ∧
    (∫ x,(J x k)^2 ∂stdGaussian E)≤C) :
    MemLp J 2 (stdGaussian E) ∧ (∫ x,‖J x‖^2 ∂stdGaussian E)≤C*(Fintype.card ι:ℝ):=by
  let γ:=stdGaussian E
  have hi (k:ι):Integrable (fun x=>(J x k)^2) γ:=(h k).1.integrable_sq
  have hn:(fun x=>‖J x‖^2)=(fun x=>∑ k,(J x k)^2):=funext (fun _=>EuclideanSpace.real_norm_sq_eq _)
  have hI:Integrable (fun x=>‖J x‖^2) γ:=hn ▸ integrable_finsetSum univ (fun k _=>hi k)
  refine ⟨(memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable).2 hI,?_⟩
  rw [hn,integral_finsetSum univ (fun k _=>hi k)]
  have H:=sum_le_sum (s:=univ) (fun k _=>(h k).2)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card ι:ℝ)] using H

omit [DecidableEq ι] in
private theorem vector_product (J:E×E→E) (hJ:Measurable J) (C:ℝ) (h:∀ y,MemLp (fun x=>J (x,y)) 2 (stdGaussian E) ∧
    (∫ x,‖J (x,y)‖^2 ∂stdGaussian E)≤C)
    (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E))) :
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    MemLp (J ∘ Ψ) 2 Γ ∧ (∫ z,‖J (Ψ z)‖^2 ∂Γ)≤C:=by
  intro Γ
  have H:=product_price (fun z=>‖J z‖) hJ.norm C (fun y=>⟨(h y).1.norm,(h y).2⟩)
  have HI:MemLp J 2 Γ:=(memLp_norm_iff hJ.aestronglyMeasurable).1 H.1
  refine ⟨HI.comp_measurePreserving hΨ,?_⟩
  have he:=integral_map hΨ.aemeasurable ((hJ.norm.pow_const 2).aestronglyMeasurable (μ:=Γ.map Ψ))
  rw [hΨ.map_eq] at he
  exact he.symm.trans_le H.2

/-- Second physical horizontal derivative on the actual product Gaussian.
The vertical read only shifts the center using the spare seed; its size
never enters the price, and any Gaussian-preserving physical orbit can
be applied before the read. The zero-time case is included. -/
theorem same_pair {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ p q,‖fderiv ℝ U p-fderiv ℝ U q‖≤‖p-q‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) {r h θ b:ℝ} (hr:0<r) (hr1:r≤1) (hh:0<h) (hh1:h≤1)
    (hθ:h^2+θ^2=1) (hb:0<b) (hbh:b<h) (Q:E×E→ℝ→E)
    (hQ:∀ p,Q p 0=p.2 ∧ ∀ t∈Icc 0 b,HasDerivWithinAt (Q p)
      ((-r) • horizontal (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) p.1 r θ (t,Q p t)) (Icc 0 b) t)
    (t:ℝ) (ht:t∈Icc 0 b) (hqm:Measurable (fun p=>Q p t)) (Y:E→E) (hY:Measurable Y)
    (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E))) :
    let F:=scaledPotential U a
    let f:=meanForce (gibbs F) F
    let ρ:=r*h
    let g:=t/h
    let w:=sqrt (1-g^2)
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let B:=if t=0 then 8*((a:ℝ)*ρ^2)^2 else rowCap ((a:ℝ)*ρ^2) g w
    let J:=fun z:E×E=>hjet f (Y z.2) r θ 2 (t,Q (Y z.2,z.1) t)
    MemLp (J ∘ Ψ) 2 Γ ∧ (∫ z,‖J (Ψ z)‖^2 ∂Γ)≤((2/h)^2*ρ⁻¹)^2*B*(Fintype.card ι:ℝ):=by
  intro F f ρ g w Γ B J
  let C:=((2/h)^2*ρ⁻¹)^2*B*(Fintype.card ι:ℝ)
  let γ:=stdGaussian E
  have hfs:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ):=
    contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
  have ht':0<1-t^2-θ^2:=by nlinarith only [mul_pos (sub_pos.mpr (ht.2.trans_lt hbh)) (add_pos_of_pos_of_nonneg hh ht.1),hθ]
  have hcent:Measurable (fun z:E×E=>Y z.2):=hY.comp measurable_snd
  let A₁:E×E→E×E:=fun z=>(Y z.2,z.1)
  let A₂:E×E→E×E:=fun z=>(Y z.2,Q (A₁ z) t)
  let L₀:E×E→E:=fun w=>hjet f w.1 r θ 2 (t,w.2)
  have h₁:Measurable A₁:=hcent.prodMk measurable_fst
  have hq:Measurable (fun z:E×E=>Q (A₁ z) t):=hqm.comp h₁
  have h₂:Measurable A₂:=hcent.prodMk hq
  have hL:Measurable L₀:=(joint_continuous (f:=f) hfs hr θ t ht' 2).measurable
  have hJ:Measurable J:=by change Measurable (L₀ ∘ A₂);exact hL.comp h₂
  apply vector_product J hJ C _ Ψ hΨ
  intro y
  by_cases h0:t=0
  · have H:=local_anchor hk ha hU hsc hLip x₀ hmode (Y y) hr hh hθ
    have hj0:(fun x:E=>J (x,y))=fun x=>hjet f (Y y) r θ 2 (0,x):=by
      funext x;change hjet f (Y y) r θ 2 (t,Q (Y y,x) t)=_;rw [h0,(hQ _).1]
    have hjE (x:E):J (x,y)=hjet f (Y y) r θ 2 (0,x):=congrFun hj0 x
    simp only [hjE]
    have HE:C=((2/h)^2*ρ⁻¹)^2*(8*((a:ℝ)*ρ^2)^2*(Fintype.card ι:ℝ)):=by
      change _ * (if t=0 then _ else _) * _ = _
      simp only [h0,ite_true,mul_assoc]
    rw [HE];exact H
  · have HE:C=((2/h)^2*ρ⁻¹)^2*rowCap ((a:ℝ)*ρ^2) g w*(Fintype.card ι:ℝ):=by
      change _ * (if t=0 then _ else _) * _ = _
      simp only [h0,ite_false]
    rw [HE]
    apply fiber_vec (fun x=>J (x,y)) (hJ.comp (measurable_id.prodMk measurable_const))
    intro k
    exact VisitHorizontalGaussianRead.same_seed_price hk ha hU hsc hLip x₀ hmode hr hr1 hh hh1 hθ hb hbh Q hQ (Y y) k t ht h0
end
end ColdStartV13.VisitHorizontalConditionedPrice
#print axioms ColdStartV13.VisitHorizontalConditionedPrice.same_pair
