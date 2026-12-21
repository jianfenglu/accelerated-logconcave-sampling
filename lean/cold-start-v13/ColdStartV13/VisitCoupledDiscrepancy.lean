import ColdStartV13.VisitStorageBridge
import ColdStartV13.ComparisonTableTree

/-!
# Local comparison discrepancy on the actual stored controller state

The same fresh shift noise cancels exactly before any probability
estimate, and the actual append/update rule gives the source Δ equation.
No approximation claim about the fresh ideal clock is used here.
-/
namespace ColdStartV13.VisitCoupledDiscrepancy

open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitCoefficients
open ColdStartV13.VisitShift
open scoped BigOperators

noncomputable section

private theorem list_linear_sub {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (xs : List (I × ℝ)) (f g : I → E) :
    (xs.map (fun aw => aw.2 • f aw.1)).sum-(xs.map (fun aw => aw.2 • g aw.1)).sum =
      (xs.map (fun aw => aw.2 • (f aw.1-g aw.1))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,smul_sub]
    rw [add_sub_add_comm,ih]
    simp only [smul_sub]

private theorem list_linear_smul {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (xs : List (I × ℝ)) (f : I → E) (b : ℝ) :
    ((xs.map (fun aw => (aw.1,b*aw.2))).map (fun aw => aw.2 • f aw.1)).sum =
      b • (xs.map (fun aw => aw.2 • f aw.1)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,mul_smul,smul_add,ih]

def correction {p d : ℕ} (row : Stored p d) (Q : Addr p → Vec d) : Vec d :=
  (row.refs.map (fun aw => aw.2 • Q aw.1)).sum

def formalCenter {p d : ℕ} (row : Stored p d) (Q : Addr p → Vec d) : Vec d :=
  row.center+correction row Q

def extendedForce {p d : ℕ} (T : ℕ) (Q : Addr p → Vec d)
    (Q' : Cube p → Vec d) (addr : Addr p) : Vec d :=
  if addr.1=T then addr.2.elim (fun _ => Q addr) Q' else Q addr

theorem preserved_force {p d : ℕ} (cfg : Config p d) (h : Good cfg)
    (Q : Addr p → Vec d) (Q' : Cube p → Vec d) (aw : Addr p × ℝ) (hw : aw∈cfg.row.refs) :
    extendedForce cfg.scope.length Q Q' aw.1 = Q aw.1 := by
  have ha := Scope.getRow_inside (h.1.1 aw hw)
  unfold extendedForce
  rw [ite_eq_right (ne_of_lt ha)]

theorem correction_extended {p d : ℕ} (cfg : Config p d) (h : Good cfg)
    (Q : Addr p → Vec d) (Q' : Cube p → Vec d) :
    correction cfg.row (extendedForce cfg.scope.length Q Q') = correction cfg.row Q := by
  unfold correction
  apply congrArg List.sum
  exact List.map_congr_left fun aw hw => by rw [preserved_force cfg h Q Q' aw hw]

def refValue {p d : ℕ} (q L : ℝ) (grad : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) (addr : Addr p) : Vec d :=
  (((referCfg cfg addr).map (fun c => visit q L grad noise k c)).getD (bad d)).value

def shiftNoise {p d : ℕ} (q : ℝ) (noise : Noise p d) (k : ℕ) (cfg : Config p d) : Vec d :=
  let R₀ := R q (cfg.row.radius*cfg.row.speed)
  let σ := ForceTree.noiseVariance (outputWeight p) k
  (cfg.row.radius*√((endpoint R₀)^2-σ*(shiftNorm cfg.scope cfg.row)^2)) • noise cfg.path .shift

def shiftWith {p d : ℕ} (q : ℝ) (noise : Noise p d) (k : ℕ) (cfg : Config p d)
    (C : Addr p → Vec d) : Vec d :=
  correction cfg.row C+shiftNoise q noise k cfg

private theorem accumulate_as_list_sum {d : ℕ} (xs : List (ℝ × Result d)) :
    accumulate xs = (xs.map fun a => a.1 • a.2.value).sum := by
  have h : ∀ (xs : List (ℝ × Result d)) (z : Vec d),
      xs.foldl (fun y a => y+a.1 • a.2.value) z =
        z+(xs.map fun a => a.1 • a.2.value).sum := by
    intro xs
    induction xs with
    | nil => intro z; simp
    | cons x xs ih => intro z; simp [ih,add_assoc]
  simpa only [accumulate,zero_add] using h xs 0

private theorem filter_zero_coeff {p d : ℕ} (xs : List (Addr p × ℝ)) (C : Addr p → Vec d) :
    ((xs.filter fun aw => aw.2 ≠ 0).map fun aw => aw.2 • C aw.1).sum =
      (xs.map fun aw => aw.2 • C aw.1).sum := by
  induction xs with
  | nil => rfl
  | cons aw xs ih =>
    simp only [decide_not] at ih
    by_cases h : aw.2=0 <;> simp [h,ih]

/-- The numerical shift computed in the actual controller is exactly
the all-column correction (including zero terms) and fresh Gaussian
innovation. No query at an invalid reference is introduced by this
reformulation, since a zero coefficient simply contributes zero. -/
theorem controller_shift_exact {p d : ℕ} (q L : ℝ) (grad : Vec d → Vec d)
    (noise : Noise p d) (k : ℕ) (cfg : Config p d) :
    accumulate ((activeRefs cfg.row).map fun aw =>
      (aw.2, ((referCfg cfg aw.1).map fun c => visit q L grad noise k c).getD (bad d))) +
      shiftNoise q noise k cfg =
      shiftWith q noise k cfg (refValue q L grad noise k cfg) := by
  unfold shiftWith correction
  rw [accumulate_as_list_sum]
  simp only [List.map_map,Function.comp_def]
  congr 1
  exact filter_zero_coeff cfg.row.refs (refValue q L grad noise k cfg)

/-- S_v−S_v° is precisely the old row's correction applied to the
differences of the reference returns. The fresh shift noise is shared. -/
theorem coupled_shift_sub {p d : ℕ} (q : ℝ) (noise : Noise p d) (k : ℕ)
    (cfg : Config p d) (C C' : Addr p → Vec d) :
    shiftWith q noise k cfg C-shiftWith q noise k cfg C' =
      correction cfg.row (fun a => C a-C' a) := by
  unfold shiftWith correction
  rw [add_sub_add_right_eq_sub,list_linear_sub]

def localNewCorrection {p d : ℕ} (q L : ℝ) (cfg : Config p d)
    (Q' : Cube p → Vec d) (j : Cube p) : Vec d :=
  let R₀ := R q (cfg.row.radius*cfg.row.speed)
  ((allCube p).map fun l => coefficient p cfg.row.radius cfg.row.speed R₀ L j l • Q' l).sum

def localComparisonCenter {p d : ℕ} (q L : ℝ) (cfg : Config p d)
    (x W G : Vec d) (Q' : Cube p → Vec d) (j : Cube p) : Vec d :=
  let R₀ := R q (cfg.row.radius*cfg.row.speed)
  x+(cfg.row.radius*tAt p R₀ j) • W+(cfg.row.radius*θAt p R₀ L j) • G+
    localNewCorrection q L cfg Q' j

theorem grid_correction_extended {p d : ℕ} (q L : ℝ) (cfg : Config p d) (h : Good cfg)
    (S G : Vec d) (Q : Addr p → Vec d) (Q' : Cube p → Vec d) (j : Cube p) :
    let R₀ := R q (cfg.row.radius*cfg.row.speed)
    let f := tAt p R₀ j/endpoint R₀
    correction (gridRows q L cfg S G j) (extendedForce cfg.scope.length Q Q') =
      (1-f) • correction cfg.row Q+localNewCorrection q L cfg Q' j := by
  intro R₀ f
  change
    (((cfg.row.refs.map (fun aw : Addr p × ℝ => (aw.1,(1-f)*aw.2))) ++
      ((allCube p).map fun v => (((cfg.scope.length,Sum.inr v) : Addr p),
        coefficient p cfg.row.radius cfg.row.speed R₀ L j v))).map
      (fun aw : Addr p × ℝ => aw.2 • extendedForce cfg.scope.length Q Q' aw.1)).sum = _
  rw [List.map_append,List.sum_append,list_linear_smul]
  change (1-f) • correction cfg.row (extendedForce cfg.scope.length Q Q')+_ = _
  rw [correction_extended cfg h]
  congr 1
  simp only [List.map_map,Function.comp_def,extendedForce,ite_true,Sum.elim_inr,localNewCorrection,R₀]

/-- Exact source Δ equation for the actual grid row, for arbitrary
scope addresses and terms. The ideal center is the same local affine
table with comparison forces and the source W,G. -/
theorem grid_delta_exact {p d : ℕ} (q L : ℝ) (cfg : Config p d) (h : Good cfg)
    (S S' x W G : Vec d) (Q : Addr p → Vec d) (Q' : Cube p → Vec d) (j : Cube p)
    (hR : endpoint (R q (cfg.row.radius*cfg.row.speed)) ≠ 0)
    (hShift : S' = correction cfg.row Q+
      (cfg.row.radius*endpoint (R q (cfg.row.radius*cfg.row.speed))) • W) :
    let f := tAt p (R q (cfg.row.radius*cfg.row.speed)) j/
      endpoint (R q (cfg.row.radius*cfg.row.speed))
    formalCenter (gridRows q L cfg S G j) (extendedForce cfg.scope.length Q Q') -
        localComparisonCenter q L cfg x W G Q' j =
      (formalCenter cfg.row Q-x)+f • (S-S') := by
  intro f
  let R₀ := R q (cfg.row.radius*cfg.row.speed)
  let f' := tAt p R₀ j/endpoint R₀
  have hf : f=f' := rfl
  have hfR : f'*(cfg.row.radius*endpoint R₀) = cfg.row.radius*tAt p R₀ j := by
    unfold f'
    field_simp [show endpoint R₀ ≠ 0 from hR]
  unfold formalCenter localComparisonCenter
  rw [grid_correction_extended q L cfg h]
  change (cfg.row.center+f' • S+(cfg.row.radius*θAt p R₀ L j) • G+
    ((1-f') • correction cfg.row Q+localNewCorrection q L cfg Q' j)) -
    (x+(cfg.row.radius*tAt p R₀ j) • W+(cfg.row.radius*θAt p R₀ L j) • G+
      localNewCorrection q L cfg Q' j) =
    (cfg.row.center+correction cfg.row Q-x)+f • (S-S')
  rw [hf,hShift,smul_sub,smul_add,smul_smul,hfR,sub_smul,one_smul]
  abel

theorem output_delta_exact {p d : ℕ} (q L : ℝ) (cfg : Config p d) (h : Good cfg)
    (S S' x W G : Vec d) (Q : Addr p → Vec d) (Q' : Cube p → Vec d) (i : Clock p)
    (hR : endpoint (R q (cfg.row.radius*cfg.row.speed)) ≠ 0)
    (hShift : S' = correction cfg.row Q+
      (cfg.row.radius*endpoint (R q (cfg.row.radius*cfg.row.speed))) • W) :
    let f := tAt p (R q (cfg.row.radius*cfg.row.speed)) (outIndex i)/
      endpoint (R q (cfg.row.radius*cfg.row.speed))
    formalCenter (outputCfg cfg (gridRows q L cfg S G) i).row
        (extendedForce cfg.scope.length Q Q') -
        localComparisonCenter q L cfg x W G Q' (outIndex i) =
      (formalCenter cfg.row Q-x)+f • (S-S') :=
  grid_delta_exact q L cfg h S S' x W G Q Q' (outIndex i) hR hShift

theorem terminal_center_exact {p d : ℕ} (cfg : Config p d)
    (Q : Addr p → Vec d) (x : Vec d) :
    cfg.row.center-x = (formalCenter cfg.row Q-x)-correction cfg.row Q := by
  unfold formalCenter
  abel


def actualGrid {p d : ℕ} (q L : ℝ) (grad : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) : Cube p → Stored p d :=
  gridRows q L cfg (shiftWith q noise k cfg (refValue q L grad noise k cfg)) (readGain noise cfg)

def outputReturns {p d : ℕ} (q L : ℝ) (grad : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) (i : Clock p) : Vec d :=
  (visit q L grad noise k (outputCfg cfg (actualGrid q L grad noise k cfg) i)).value

theorem controller_aux_value {p d : ℕ} (q L : ℝ) (grad : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) (hAux : cfg.task = .auxiliary) :
    (visit q L grad noise (k+1) cfg).value =
      ForceTree.mean (outputWeight p) (outputReturns q L grad noise k cfg) -
        cfg.row.speed⁻¹ • readGain noise cfg := by
  rw [visit]
  dsimp only
  have hNoDecode : cfg.task ≠ .decode := by simp [hAux]
  rw [ite_eq_right hNoDecode,ite_eq_left hAux]
  rw [← shiftNoise,controller_shift_exact]
  rw [accumulate_as_list_sum,ForceTree.mean,Fin.sum_univ_def]
  simp only [List.map_map,Function.comp_def,outputReturns,actualGrid]

section Normed

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def approxClock (ω : I → ℝ) (δ : ℝ) (G Q : E) (childQ : I → E) : E :=
  G+δ • (Q-ForceTree.mean ω childQ)

def idealAuxReturn (ω : I → ℝ) (δ : ℝ) (Gstar Q : E) (C' childQ : I → E) : E :=
  Q+ForceTree.mean ω (fun i => C' i-childQ i)-δ⁻¹ • Gstar

/-- The weighted child errors and the numerical clock-fit residual
are the only two terms in the auxiliary return error. -/
theorem aux_discrepancy (ω : I → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (G Gstar Q : E)
    (C C' childQ : I → E) :
    (ForceTree.mean ω C-δ⁻¹ • G)-idealAuxReturn ω δ Gstar Q C' childQ =
      ForceTree.mean ω (fun i => C i-C' i)-
        δ⁻¹ • (approxClock ω δ G Q childQ-Gstar) := by
  unfold idealAuxReturn approxClock
  simp only [ForceTree.mean_sub,smul_sub,smul_add,inv_smul_smul₀ hδ]
  abel

theorem aux_error_of_clock_fit (ω : I → ℝ) (hw : ∀ i, 0 ≤ ω i)
    (hw1 : ∑ i, ω i = 1) {δ : ℝ} (hδ : 1/2 ≤ δ) (G Gstar Q : E)
    (C C' childQ : I → E) {D ε : ℝ}
    (hChild : ∀ i, ‖C i-C' i‖ ≤ D)
    (hFit : ‖approxClock ω δ G Q childQ-Gstar‖ ≤ ε/2) :
    ‖(ForceTree.mean ω C-δ⁻¹ • G)-idealAuxReturn ω δ Gstar Q C' childQ‖ ≤ D+ε := by
  have hd : 0 < δ := by positivity
  rw [aux_discrepancy ω hd.ne']
  refine (norm_sub_le _ _).trans (add_le_add (ForceTree.norm_mean_le ω hw hw1 _ hChild) ?_)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  have he : 0 ≤ ε/2 := (norm_nonneg _).trans hFit
  have h₂ : δ⁻¹ ≤ 2 := by rw [← one_div,div_le_iff₀ hd]; linarith
  calc
    _ ≤ δ⁻¹*(ε/2) := mul_le_mul_of_nonneg_left hFit (inv_nonneg.mpr hd.le)
    _ ≤ 2*(ε/2) := mul_le_mul_of_nonneg_right h₂ he
    _ = ε := by ring

end Normed

theorem actual_aux_discrepancy {p d : ℕ} (q L : ℝ) (grad : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) (hAux : cfg.task = .auxiliary) (hδ : cfg.row.speed ≠ 0)
    (Gstar Q : Vec d) (C' childQ : Clock p → Vec d) :
    let ω := outputWeight p
    let δ := cfg.row.speed
    let G := readGain noise cfg
    (visit q L grad noise (k+1) cfg).value-idealAuxReturn ω δ Gstar Q C' childQ =
      ForceTree.mean ω (fun i => outputReturns q L grad noise k cfg i-C' i)-
        δ⁻¹ • (approxClock ω δ G Q childQ-Gstar) := by
  intro ω δ G
  rw [controller_aux_value q L grad noise k cfg hAux]
  exact aux_discrepancy ω hδ G Gstar Q _ C' childQ

end
end ColdStartV13.VisitCoupledDiscrepancy
