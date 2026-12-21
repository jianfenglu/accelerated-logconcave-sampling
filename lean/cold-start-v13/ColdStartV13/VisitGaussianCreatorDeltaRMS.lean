import ColdStartV13.VisitGaussianOffTreeCreatorError
import ColdStartV13.VisitGaussianZeroMismatch

namespace ColdStartV13.VisitGaussianCreatorDeltaRMS
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCreatorError
open ColdStartV13.VisitGaussianInitialMismatch (rms mem_linear linear_error)
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem toLp_sum_map {I : Type} (l : List I) (f : I→Vec d) :
    (toLp 2 ((l.map f).sum) : E)=(l.map (fun a=>(toLp 2 (f a) : E))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,WithLp.toLp_add,ih]

private theorem list_sum_fin {I F : Type} [AddCommMonoid F] (l : List I) (f : I→F) :
    (l.map f).sum=∑j : Fin l.length,f (l.get j) := by
  calc
    _ = ((List.ofFn (fun i : Fin l.length=>l.get i)).map f).sum := by
      rw [show (List.ofFn (fun i : Fin l.length=>l.get i))=l from List.ofFn_getElem]
    _ = _ := by simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]

/-- A creator edge uses its own actual ordered active-reference list.
The comparison and execution share the physical ancilla N and G.
With the actual fitted Q correction used on both sides, the creator
discrepancy is exactly the difference of formal centers. -/
def delta {p : ℕ} (e c : Config p d) : E :=
  toLp 2 e.row.center-toLp 2 c.row.center

theorem delta_correction {p : ℕ} (e c : Config p d) (BQ : E) :
    (toLp 2 e.row.center+BQ)-(toLp 2 c.row.center+BQ)=delta e c := by
  rw [delta,add_sub_add_right_eq_sub]

def raw {p : ℕ} (q : ℝ) (k : ℕ) (c : Config p d) (f : Addr p→E) (N : Vec d) : Vec d :=
  let ρ:=R q (c.row.radius*c.row.speed)
  ((activeRefs c.row).map (fun a=>a.2 • ofLp (f a.1))).sum+
    (c.row.radius * Real.sqrt ((VisitShift.endpoint ρ)^2 -
      ForceTree.noiseVariance (outputWeight p) k*shiftNorm c.scope c.row^2)) • N

/-- Literal row at a stored grid address; copying its speed to an
output row does not alter its formal center or this equality. -/
theorem grid {p : ℕ} {q L : ℝ} (k : ℕ) (e c : Config p d) (h : layout e=layout c)
    (F F' : Addr p→E) (N G : Vec d) (j : Cube p) :
    let ρ:=R q (e.row.radius*e.row.speed)
    let frac:=tAt p ρ j/VisitShift.endpoint ρ
    (toLp 2 (gridRows q L e (raw q k e F N) G j).center : E) -
       toLp 2 (gridRows q L c (raw q k c F' N) G j).center =
      delta e c+frac • ∑ i : Fin (activeRefs e.row).length,
        let a:=(activeRefs e.row).get i
        a.2 • (F a.1-F' a.1) := by
  intro ρ frac
  have hShift := raw_shift_sub q k h (fun j=>ofLp (F j)) (fun j=>ofLp (F' j)) N
  change raw q k e F N-raw q k c F' N =
    ((activeRefs e.row).map (fun aw=>aw.2 • (ofLp (F aw.1)-ofLp (F' aw.1)))).sum at hShift
  have hGrid := grid_center_sub q L h (raw q k e F N) (raw q k c F' N) G j
  change (gridRows q L e (raw q k e F N) G j).center -
      (gridRows q L c (raw q k c F' N) G j).center =
    (e.row.center-c.row.center)+frac • (raw q k e F N-raw q k c F' N) at hGrid
  rw [←WithLp.toLp_sub,hGrid,hShift,WithLp.toLp_add,WithLp.toLp_smul,
    WithLp.toLp_sub,toLp_sum_map,list_sum_fin]
  simp only [delta,WithLp.toLp_smul,WithLp.toLp_sub,WithLp.toLp_ofLp]

/-- The actual creator-link inequality used by the weighted maximum.
The factor `frac` is the native physical anchor fraction in [0,1].
The child indexing is by the creator's original storage addresses,
not by the last visit which happened to reread a stored row. -/
theorem price {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ} {q L : ℝ} (k : ℕ)
    (exec cmp : Ω→Config p d) (hl : ∀x,layout (exec x)=layout (cmp x))
    (ref : List (Addr p×ℝ)) (href : ∀x,activeRefs (exec x).row=ref)
    (ρ : ℝ) (hρeq : ∀x,R q ((exec x).row.radius*(exec x).row.speed)=ρ)
    (hρ : 0<ρ) (hρ' : ρ≤1/2)
    (F F' : Addr p→Ω→E) (N G : Ω→Vec d) (j : Cube p)
    (hParent : MemLp (fun x=>delta (exec x) (cmp x)) 2 μ)
    (hRef : ∀i : Fin ref.length,MemLp (fun x=>F (ref.get i).1 x-F' (ref.get i).1 x) 2 μ) :
    let D := fun x=>(toLp 2 (gridRows q L (exec x)
       (raw q k (exec x) (fun a=>F a x) (N x)) (G x) j).center : E)
      -toLp 2 (gridRows q L (cmp x)
       (raw q k (cmp x) (fun a=>F' a x) (N x)) (G x) j).center
    MemLp D 2 μ ∧ rms μ D≤rms μ (fun x=>delta (exec x) (cmp x))+
      ∑ i : Fin ref.length,|(ref.get i).2| * rms μ (fun x=>F (ref.get i).1 x-F' (ref.get i).1 x) := by
  intro D
  let frac:=tAt p ρ j/VisitShift.endpoint ρ
  let f := fun (i:Fin ref.length) x=>F (ref.get i).1 x-F' (ref.get i).1 x
  let a := fun i : Fin ref.length=>frac*(ref.get i).2
  let parent := fun x=>delta (exec x) (cmp x)
  have hlt : 0<VisitShift.endpoint ρ := Real.sqrt_pos.2 (by nlinarith)
  have hT := time_bounds p ρ
    (QuadratureError.node_mem_unitInterval (2^p) j.2.1).1
    (QuadratureError.node_mem_unitInterval (2^p) j.2.1).2
  have hFrac0 : 0≤frac := div_nonneg hT.1 hlt.le
  have hFrac1 : frac≤1 := (div_le_one hlt).mpr hT.2
  have hD x : D x=parent x+∑i,a i • f i x := by
    have H := grid (q:=q) (L:=L) k (exec x) (cmp x) (hl x)
      (fun b=>F b x) (fun b=>F' b x) (N x) (G x) j
    dsimp only at H
    rw [hρeq x,href x] at H
    simpa only [D,parent,frac,a,f,Finset.smul_sum,smul_smul] using H
  have hM := mem_linear μ a f parent D hRef hParent hD
  refine ⟨hM,(linear_error μ a f hRef parent D hParent hM hD).trans (add_le_add (le_refl (rms μ parent)) ?_)⟩
  apply Finset.sum_le_sum
  intro i _
  simp only [a,abs_mul,abs_of_nonneg hFrac0]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hFrac1)
    ENNReal.toReal_nonneg

end
end ColdStartV13.VisitGaussianCreatorDeltaRMS
#print axioms ColdStartV13.VisitGaussianCreatorDeltaRMS.grid
#print axioms ColdStartV13.VisitGaussianCreatorDeltaRMS.price
