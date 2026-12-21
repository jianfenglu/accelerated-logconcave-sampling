import ColdStartV13.VisitGaussianOffTreeFitScale

namespace ColdStartV13.VisitGaussianOffTreeSolve
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientLocalCPrecision ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonImpulseGrowth ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open scoped NNReal
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

structure Valid (C:Data d) (r R δ:ℝ) : Prop where
  radius : C.q^C.k≤r
  radius_hi : r≤1
  speed : 1/2≤δ
  scale : r*δ≤(C.q^16)⁻¹
  ratio : C.q^2≤R
  ratio_hi : R≤1/2

theorem radius_pos (C:Data d) {r R δ:ℝ} (h:Valid C r R δ):0<r:=
  (pow_pos C.frame.q_pos _).trans_le h.radius

theorem ratio_pos (C:Data d) {r R δ:ℝ} (h:Valid C r R δ):0<R:=
  (sq_pos_of_pos C.frame.q_pos).trans_le h.ratio

def bound (C:Data d) {r R δ:ℝ} (h:Valid C r R δ):ℝ≥0:=
  ⟨(Fintype.card (Cube C.p):ℝ)*(112*(r*δ)/(R^2*C.L)),
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (radius_pos C h).le ((by norm_num:(0:ℝ)≤1/2).trans h.speed)))
      (mul_nonneg (sq_nonneg R) (Nat.cast_nonneg _)))⟩

theorem budget (C:Data d) {r R δ:ℝ} (h:Valid C r R δ):
    (∀j:Cube C.p,(∑k,|coefficient C.p r δ R C.L j k|)≤(bound C h:ℝ)) ∧
      C.a*(bound C h:ℝ)≤1/4:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hN,hC⟩:=
    VisitGaussianOffTreeFitScale.budget C h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi
  exact ⟨hN,hC⟩

theorem contracts (C:Data d) {r R δ:ℝ} (h:Valid C r R δ):C.frame.lip*bound C h<1:=by
  have H:(C.frame.lip:ℝ)*(bound C h:ℝ)<1:=by
    rw [(frame_price C).1]
    exact (budget C h).2.trans_lt (by norm_num)
  exact_mod_cast H

def nodeForce (C:Data d) (r R:ℝ) (j:Cube C.p):E→E:=
  C.frame.force (r*scale C.p R C.L j)

theorem force_lip (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (j:Cube C.p):
    LipschitzWith C.frame.lip (nodeForce C r R j):=by
  obtain ⟨h₀,h₁⟩:=scale_bounds (p:=C.p) (ratio_pos C h) h.ratio_hi C.frame.L_floor j
  exact C.frame.force_lip (mul_pos (radius_pos C h) h₀)
    ((mul_le_of_le_one_right (radius_pos C h).le h₁).trans h.radius_hi)

def rhs (C:Data d) (r R:ℝ) (x:E) (z:Z) (j:Cube C.p):E:=
  x+(r*tAt C.p R j) • z.1+(r*θAt C.p R C.L j) • z.2

def fit (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E) (z:Z):Cube C.p→E:=
  ImplicitRowMap.solve (coefficient C.p r δ R C.L) (nodeForce C r R)
    (force_lip C h) (budget C h).1 (contracts C h) (rhs C r R x z)

def forceFit (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E) (z:Z) (j:Cube C.p):E:=
  nodeForce C r R j (fit C h x z j)

theorem fit_eq (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E) (z:Z) (j:Cube C.p):
    fit C h x z j=rhs C r R x z j+∑k,coefficient C.p r δ R C.L j k • forceFit C h x z k:=
  congrFun (ImplicitRowMap.solve_eq _ _ (force_lip C h) (budget C h).1 (contracts C h) _) j

theorem rhs_lip (C:Data d) (r R:ℝ) (x:E):
    ∃K:ℝ≥0,LipschitzWith K (rhs C r R x):=by
  let k:=fun j:Cube C.p=>‖r*tAt C.p R j‖₊+‖r*θAt C.p R C.L j‖₊
  refine ⟨∑j,k j,pi_lipschitz fun j=>?_⟩
  have hw:=smul_lipschitz (LipschitzWith.prod_fst (α:=E) (β:=E)) (r*tAt C.p R j)
  have hg:=smul_lipschitz (LipschitzWith.prod_snd (α:=E) (β:=E)) (r*θAt C.p R C.L j)
  have hL:LipschitzWith (k j) (fun z=>rhs C r R x z j):=by
    simpa only [rhs,k,mul_one,zero_add] using
      (((LipschitzWith.const (α:=Z) x).add hw).add hg)
  exact hL.weaken (Finset.single_le_sum (f:=k) (fun _ _=>bot_le) (Finset.mem_univ j))

theorem finite (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E) (j:Cube C.p):
    MemLp (fun z=>fit C h x z j) 2 Γ ∧ MemLp (fun z=>forceFit C h x z j) 2 Γ:=by
  obtain ⟨_,hR⟩:=rhs_lip C r R x
  have hl:=solve_lipschitz _ _ (force_lip C h) (budget C h).1 (contracts C h)
  have hfit:= (pi_eval_lipschitz j).comp (hl.comp hR)
  exact ⟨VisitFreshAutomaticRMS.of_lip Γ _ hfit,
    VisitFreshAutomaticRMS.of_lip Γ _ ((force_lip C h j).comp hfit)⟩

/-- The generic random contraction applied to the exact off-tree
coefficient row, preserving both center and force costs. -/
theorem stable (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E)
    (Y:Cube C.p→Z→E) (mY:∀j,MemLp (Y j) 2 Γ)
    (mQ:∀j,MemLp (fun z=>nodeForce C r R j (Y j z)) 2 Γ) (e:ℝ) (he:0≤e):
    let Q:=fun j z=>nodeForce C r R j (Y j z)
    let Err:=fun (j:Cube C.p) z=>rhs C r R x z j+(∑k,coefficient C.p r δ R C.L j k • Q k z)-Y j z
    (∀j,MemLp (Err j) 2 Γ ∧ rms Γ (Err j)≤e)→
    ∀j,let DC:=fun z=>fit C h x z j-Y j z
      let DQ:=fun z=>forceFit C h x z j-Q j z
      let b:=e/(1-C.a*(bound C h:ℝ))
      (MemLp DC 2 Γ ∧ rms Γ DC≤b) ∧ (MemLp DQ 2 Γ ∧ rms Γ DQ≤C.a*b):=by
  intro Q Err H
  let DC:=fun j z=>fit C h x z j-Y j z
  let DQ:=fun j z=>forceFit C h x z j-Q j z
  have mC(j):MemLp (DC j) 2 Γ:=(finite C h x j).1.sub (mY j)
  have mD(j):MemLp (DQ j) 2 Γ:=(finite C h x j).2.sub (mQ j)
  have eq(j:Cube C.p)(z:Z):DC j z=Err j z+∑k,coefficient C.p r δ R C.L j k • DQ k z:=by
    dsimp only [DC,DQ,Err]
    rw [fit_eq]
    simp_rw [smul_sub,Finset.sum_sub_distrib]
    abel
  have hb(j:Cube C.p)(z:Z):‖DQ j z‖≤(C.frame.lip:ℝ)*‖DC j z‖:=
    (force_lip C h j).norm_sub_le _ _
  have HP:=VisitGaussianNativeCenterTransfer.rows Γ (coefficient C.p r δ R C.L) C.frame.lip
    (bound C h) e he (contracts C h) (budget C h).1 DC DQ Err mC mD
    (fun j=>(H j).1) eq hb (fun j=>(H j).2)
  intro j A B b
  exact ⟨⟨mC j,by simpa only [b,(frame_price C).1] using (HP j).1⟩,
    ⟨mD j,by simpa only [b,(frame_price C).1] using (HP j).2⟩⟩
end
end ColdStartV13.VisitGaussianOffTreeSolve

#print axioms ColdStartV13.VisitGaussianOffTreeSolve.fit_eq
#print axioms ColdStartV13.VisitGaussianOffTreeSolve.stable
