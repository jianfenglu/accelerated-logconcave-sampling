import ColdStartV13.VisitGaussianCreatorCoefficientBudget
import ColdStartV13.VisitGaussianOffTreeLive

namespace ColdStartV13.VisitGaussianV0704Step22ScheduledCoefficient
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianNativeCreatorStamp ColdStartV13.VisitGaussianCreatorBlockScale
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitStorageBridge
open ColdStartV13.ComparisonTableBounds ColdStartV13.Precision
noncomputable section
variable {d : ℕ}

private theorem scope_length {a k s b : ℕ} {cfg : Config (s*a) d}
    (h : Live a k s d b cfg) : cfg.scope.length≤b+1 := by
  induction h with
  | root task X Z i => rfl
  | @reference b cfg cfg' prev p href hd ih =>
    unfold referCfg at href
    cases hRow:cfg.scope.getRow p with
    | none => simp [hRow] at href
    | some r =>
      have he : {cfg with row:=r,path:=.reference p::cfg.path,task:=.auxiliary}=cfg' :=
        Option.some.inj (by simpa only [hRow,Option.map_some] using href)
      rw [←he]
      exact ih.trans (Nat.le_succ _)
  | output _ S G i hd ih =>
    change (_++[_]).length≤_
    simp only [List.length_append,List.length_singleton]
    omega

private theorem block_size (C : Data d) : (blockSize C.p:ℝ)≤8*C.q⁻¹ := by
  have hEq : blockSize C.p=Fintype.card (Cube C.p) := by
    simp only [blockSize,Cube,Clock,Axis,Fintype.card_prod,Fintype.card_fin]
    ring
  have he : (2^C.p:ℕ)^4=Precision.n C.A C.k := by
    rw [Precision.n,Precision.M₀_dyadic (rfl : C.k=2^C.s)]
    rfl
  have hSize (a : ℕ) (k : ℕ) (h : blockSize C.p≤8*n a k) :
      (blockSize C.p:ℝ)≤8*(n a k:ℝ) := by exact_mod_cast h
  have hs : blockSize C.p≤8*Precision.n C.A C.k := by
    rw [hEq,←he]
    exact card_cube_le C.p
  have hn : (Precision.n C.A C.k:ℝ)≤C.q⁻¹ := by
    have h1 : (1:ℝ)≤Precision.n C.A C.k := by
      have hk : 0<C.k := by have := C.k16;omega
      have h : 0<Precision.n C.A C.k := by unfold Precision.n Precision.M₀;positivity
      exact_mod_cast (show 1≤Precision.n C.A C.k from h)
    change (Precision.n C.A C.k:ℝ)≤(((Precision.n C.A C.k:ℝ)^C.k)⁻¹)⁻¹
    rw [inv_inv]
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤C.k by have := C.k16;omega)
  exact (hSize C.A C.k hs).trans (mul_le_mul_of_nonneg_left hn (by norm_num))

/-- Original scheduled coefficient absolute sum. Length of stored
scope and cardinality of an actual cube are explicitly absorbed,
not assumed uniformly small. -/
theorem actual (C : Data d) {s : State C.p d} {b k : ℕ} (h : Ready C b k s.cfg)
    (hOrigin : VisitGaussianCreatorBlockScale.Invariant C.q s)
    (hCoeff : VisitGaussianCreatorCoefficientBudget.Invariant C.q s) :
    let l:=activeRefs s.cfg.row
    ∑ i : Fin l.length, |(l.get i).2|≤(C.q^18)⁻¹*τ s.cfg.row := by
  intro l
  have hA : 1≤C.A := by have := C.hA;omega
  have hq : 0<C.q := C.frame.q_pos
  have hQ : C.q≤1/2 := by
    have hn : 2≤Precision.n C.A C.k := by
      have hm : C.k≤Precision.M₀ C.A C.k :=
        Nat.le_self_pow (by omega) _
      exact (show 2≤C.k by have := C.k16;omega).trans
        (hm.trans (Nat.le_self_pow (by decide : 4≠0) _))
    exact (VisitScales.schedule_q (show 1≤C.k by have := C.k16;omega) hn).2.1
  have hGood := (shapes C h.1).1
  have hLen : l.length≤C.k*blockSize C.p := by
    refine (List.length_filter_le _ _).trans (hGood.1.2.trans ?_)
    exact Nat.mul_le_mul_right _ (scope_length h.1 |>.trans (by have := h.2;omega))
  have hLen' : (l.length:ℝ)≤(C.k:ℝ)*(blockSize C.p:ℝ) := by exact_mod_cast hLen
  have hK : (C.k:ℝ)≤C.q⁻¹ := VisitScheduledAccuracy.schedule_depth_le_inverse_q C.k16 hA
  have hLenB : (l.length:ℝ)≤8*(C.q^2)⁻¹ := by
    refine hLen'.trans ((mul_le_mul hK (block_size C) (by positivity) (by positivity)).trans_eq ?_)
    rw [pow_two,mul_inv]
    ring
  have hV := valid C h
  have ht : 0≤τ s.cfg.row := mul_nonneg (VisitGaussianOffTreeSolve.radius_pos C hV).le
    ((by norm_num : (0:ℝ)≤1/2).trans hV.speed)
  have hL1 := VisitGaussianCreatorCoefficientBudget.l1 hq hGood hOrigin hCoeff
  have hNum : (896:ℝ)≤(C.q^10)⁻¹ := by
    have hμ := pow_le_pow_left₀ hq.le hQ 10
    have hI := inv_anti₀ (pow_pos hq 10) hμ
    norm_num at hI
    linarith
  calc
    _ ≤ ((l.length:ℝ)*(112/C.q^6))*τ s.cfg.row := hL1
    _ ≤ ((8*(C.q^2)⁻¹)*(112/C.q^6))*τ s.cfg.row :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLenB (by positivity)) ht
    _ = (896*(C.q^8)⁻¹)*τ s.cfg.row := by field_simp [hq.ne'];ring
    _ ≤ (((C.q^10)⁻¹)*(C.q^8)⁻¹)*τ s.cfg.row :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNum (by positivity)) ht
    _ = _ := by rw [←mul_inv,←pow_add]

end
end ColdStartV13.VisitGaussianV0704Step22ScheduledCoefficient
#print axioms ColdStartV13.VisitGaussianV0704Step22ScheduledCoefficient.actual
