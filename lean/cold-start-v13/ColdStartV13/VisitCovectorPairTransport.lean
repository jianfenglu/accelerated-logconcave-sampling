import ColdStartV13.VisitTimeChartContinuity
namespace ColdStartV13.VisitCovectorPairTransport
open Set Filter
open scoped Topology
open ColdStartV13.VisitChartDivergence
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 650000
def dir (f : E→ℝ) (w : E) (x : E) := fderiv ℝ f x w
def timeRate (f : ℝ×E→ℝ) (t : ℝ) (x : E) := fderiv ℝ f (t,x) (1,0)
def spaceRead (f : ℝ×E→ℝ) (u : E) (z : ℝ×E) := fderiv ℝ f z (0,u)

theorem spatial_slices (L : ℝ×E→ℝ) (u : E) (t : ℝ)
    (hL : ∀ x,DifferentiableAt ℝ L (t,x)) :
    (fun x => spaceRead L u (t,x)) = dir (fun x => L (t,x)) u := by
  funext x
  exact (congrArg (fun B : E→L[ℝ]ℝ => B u)
    (((hL x).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv)).symm

/-- For a genuine moving density chart, local C² of the logarithm proves
the mixed time/space derivative, not an assumed commutation identity. -/
theorem material_chain (L : ℝ×E→ℝ) (t : ℝ) (Y : ℝ→E) (v u : E)
    (hL : ∀ x,ContDiffAt ℝ 2 L (t,x)) (hY : HasDerivAt Y v t) :
    HasDerivAt (fun s => spaceRead L u (s,Y s))
      (dir (timeRate L t) u (Y t) + dir (dir (fun x => L (t,x)) u) v (Y t)) t := by
  let x := Y t
  let H := fderiv ℝ (fderiv ℝ L) (t,x)
  let a : ℝ×E := (1,0)
  let b : ℝ×E := (0,u)
  let c : ℝ×E := (0,v)
  have hDL := ((hL x).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  let ev := ContinuousLinearMap.apply ℝ ℝ b
  let et := ContinuousLinearMap.apply ℝ ℝ a
  have hR : HasFDerivAt (spaceRead L u) (ev.comp H) (t,x) := ev.hasFDerivAt.comp _ hDL.hasFDerivAt
  have hT : HasFDerivAt (fun z : ℝ×E => fderiv ℝ L z a) (et.comp H) (t,x) := et.hasFDerivAt.comp _ hDL.hasFDerivAt
  have ht := (hT.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  have hsp := (hR.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  have he := spatial_slices L u t (fun y => (hL y).differentiableAt (by norm_num))
  have hd := hR.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hY)
  have h₁ : dir (timeRate L t) u x = H b a := congrArg (fun B : E→L[ℝ]ℝ => B u) ht
  have h₂ : dir (dir (fun y => L (t,y)) u) v x = H c b := by
    rw [← he]; exact congrArg (fun B : E→L[ℝ]ℝ => B v) hsp
  have hsym : H a b = H b a := (hL x).isSymmSndFDerivAt (by simp) _ _
  change HasDerivAt _ (dir (timeRate L t) u x + dir (dir (fun y => L (t,y)) u) v x) t
  rw [h₁,h₂,← hsym]
  apply hd.congr_deriv
  change H (1,v) b = _
  rw [show ((1:ℝ),v) = a+c from by simp [a,c],map_add]
  rfl

/-- Native covector form of the pointwise relative-score reaction in the
manuscript. No inner product on the product-sup norm and no regularity
assumption on the divergence of the *reference* velocity are needed. -/
theorem material_reaction (L : ℝ×E→ℝ) (t : ℝ) (J : E→ℝ) (B V : E→E) (dV : E→ℝ)
    (Y : ℝ→E) (u : E) (hL : ∀ x,ContDiffAt ℝ 2 L (t,x)) (hJ : ContDiff ℝ 2 J)
    (hB : Differentiable ℝ B) (hV : Differentiable ℝ V) (hdiv : Differentiable ℝ dV)
    (hRate : ∀ x, timeRate L t x = -dV x -
      fderiv ℝ (fun y => L (t,y)) x (B x+V x) + fderiv ℝ J x (V x))
    (hY : HasDerivAt Y (B (Y t)+V (Y t)) t) :
    let x := Y t
    let l := fun y => L (t,y)
    HasDerivAt (fun s => spaceRead L u (s,Y s))
      (fderiv ℝ (fderiv ℝ J) x u (V x) - fderiv ℝ l x (fderiv ℝ B x u) -
      dir dV u x + (fderiv ℝ J x - fderiv ℝ l x) (fderiv ℝ V x u)) t := by
  intro x l
  let W := fun y => B y+V y
  let H := fderiv ℝ (fderiv ℝ l) x
  let K := fderiv ℝ (fderiv ℝ J) x
  have hll : ContDiffAt ℝ 2 l x := (hL x).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (hll.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hjd := (hJ.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  have hA := hd.hasFDerivAt.clm_apply ((hB x).hasFDerivAt.add (hV x).hasFDerivAt)
  have hC := hjd.hasFDerivAt.clm_apply (hV x).hasFDerivAt
  have hr := ((((hdiv x).hasFDerivAt.neg).sub hA).add hC).fderiv
  have h₁ : dir (timeRate L t) u x =
      -dir dV u x -(fderiv ℝ l x (fderiv ℝ B x u + fderiv ℝ V x u)+H u (W x)) +
      (fderiv ℝ J x (fderiv ℝ V x u)+K u (V x)) := by
    rw [dir,funext hRate]
    exact congrArg (fun A : E→L[ℝ]ℝ => A u) hr
  have h₂ : dir (dir l u) (W x) x = H (W x) u :=
    congrArg (fun A : E→L[ℝ]ℝ => A (W x))
      (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hd.hasFDerivAt).fderiv)
  have hsym : H u (W x) = H (W x) u := hll.isSymmSndFDerivAt (by simp) _ _
  apply (material_chain L t Y (W x) u hL hY).congr_deriv
  change dir (timeRate L t) u x + dir (dir l u) (W x) x = _
  rw [h₁,h₂,hsym,map_add]
  change _ = K u (V x) - _ - _ + (fderiv ℝ J x (fderiv ℝ V x u)-fderiv ℝ l x (fderiv ℝ V x u))
  ring
end
end ColdStartV13.VisitCovectorPairTransport
#print axioms ColdStartV13.VisitCovectorPairTransport.material_reaction
