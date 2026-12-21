import ColdStartV13.V0806InitialInverseConjugacy
import ColdStartV13.V0806PaddedTranspose

/-! Active root price on the actual continuous initial chart, evaluated
directly at the observed full array. The Hessians are those of the
original active discrete initial table, evaluated before the very same
inverse. The tested covector is arbitrary in the full ambient array. -/
namespace ColdStartV13.V0806InitialActiveTranspose
open ContinuousLinearMap Set MeasureTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitInitialFejerSupport (activeRoots)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitInverseScoreBanks (score)
open ColdStartV13.V0806InitialInverseConjugacy (correction)
open ColdStartV13.V0806SignedAmbientJets (arrayDerivative frozenTranspose)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.ForceMixing (smoothHessian)
open ColdStartV13.ComparisonTableTree (rootRadius rootRadius_bounds)
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open scoped BigOperators NNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "T" => X×X
local notation "W" => V (Bool×Fin d)
local notation "A" => ArraySpace m d
local notation "S" => X×A

def active (D : Data d) (x z v : X) : ℝ :=
  ∑ j ∈ activeRoots D.p,
    smoothHessian (gibbs (scaledPotential D.U D.a)) (rootRadius D.p j)
      (D.frame.rootSolve x z j) v v

private theorem active_nonneg (D : Data d) (x z v : X) : 0≤active D x z v := by
  apply Finset.sum_nonneg
  intro j _
  obtain ⟨h₁,h₂⟩ := rootRadius_bounds D.p j
  have h := (v13_normalized_posterior_curvature D.hk D.pars.1 h₁ h₂ D.hsc
    (D.hU.differentiable one_ne_zero) D.hlip D.x₀ D.hmode).2.1 (D.frame.rootSolve x z j) v
  have hk : 0<D.κ := zero_lt_one.trans_le D.hk
  exact (mul_nonneg (div_nonneg D.pars.1.le (add_nonneg hk.le D.pars.1.le)) (sq_nonneg ‖v‖)).trans h.1

private theorem exact_weight (D : Data d) (x z v : X) :
    blockReference (fun w=>active D (projectBlock false (twoBlock (x,z)))
      (projectBlock true (twoBlock (x,z))) (WithLp.toLp 2 w)/D.a)
      (fun i=>includeBlock true v i) = active D x z v/D.a := by
  rw [twoBlock_fst,twoBlock_snd]
  unfold blockReference
  rw [Fintype.sum_bool]
  have hv (b : Bool) : (WithLp.toLp 2 (fun i=>includeBlock true v (b,i)) : X)=
      if b then v else 0 := by
    apply PiLp.ext
    intro i
    cases b <;> simp
  have hZero : active D x z (0:X)=0 := by simp [active,smoothHessian]
  have hf := hv false
  have ht := hv true
  simp only [Bool.false_eq_true,ite_false] at hf
  simp only [ite_true] at ht
  change active D x z (WithLp.toLp 2 (fun i=>includeBlock true v (true,i)))/D.a+
    active D x z (WithLp.toLp 2 (fun i=>includeBlock true v (false,i)))/D.a=_
  rw [hf,ht,hZero,zero_div,add_zero]

private theorem array_slice (E : S≃S) (hE : Differentiable ℝ E) (x : X) (y : A) :
    arrayDerivative E (x,y)=fderiv ℝ (fun b : A=>(E (x,b)).2) y :=
  (((snd ℝ X A).hasFDerivAt.comp y
    ((hE (x,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) x y))).fderiv).symm

set_option maxHeartbeats 550000 in
private theorem path_bound (D : Data d) (e : T≃T)
    (hKeep : ∀ x z,(e.symm (x,z)).1=x)
    (hPrice : ∀ x z x' z', ‖((e.symm (x,z)).2-z)-((e.symm (x',z')).2-z')‖≤
      D.a*(‖x-x'‖+(1/2)*‖z-z'‖))
    (x w : X) : ‖fderiv ℝ (fun y : X=>twoBlock (e.symm (y,w))) x‖≤2 := by
  have hq : D.q≤1 := by nlinarith [D.frame.q_pos,D.frame.q_ceil,sq_nonneg (D.q-1)]
  have ha : D.a≤1 := pow_le_one₀ D.frame.q_pos.le hq
  have h : LipschitzWith 2 (fun y : X=>twoBlock (e.symm (y,w))) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm,dist_eq_norm]
    rw [←(twoBlock (ι:=Fin d)).map_sub]
    have hh : ‖e.symm (a,w)-e.symm (b,w)‖≤‖a-b‖ := by
      change max ‖(e.symm (a,w)).1-(e.symm (b,w)).1‖
        ‖(e.symm (a,w)).2-(e.symm (b,w)).2‖≤‖a-b‖
      rw [hKeep,hKeep]
      apply max_le le_rfl
      have hh := hPrice a w b w
      rw [sub_self,norm_zero,mul_zero,add_zero,
        show (e.symm (a,w)).2-w-((e.symm (b,w)).2-w)=(e.symm (a,w)).2-(e.symm (b,w)).2 by abel] at hh
      exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) ha)
    exact ((twoBlock (ι:=Fin d)).le_opNorm (e.symm (a,w)-e.symm (b,w))).trans
      (mul_le_mul twoBlock_norm hh (norm_nonneg _) (by norm_num))
  exact norm_fderiv_le_of_lipschitz ℝ h

private theorem root_price (D : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (e : T≃T)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hRead : ∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z)))
    (hPrice : ∀ x z x' z', ‖((e.symm (x,z)).2-z)-((e.symm (x',z')).2-z')‖≤
      D.a*(‖x-x'‖+(1/2)*‖z-z'‖))
    (x w v : X) {J : Type} [Fintype J] (b : OrthonormalBasis J ℝ X) :
    let G := fun y : X=>(fderiv ℝ (fun z : X=>(e.symm (y,z)).2) w).adjoint v
    let H := active D x (e.symm (x,w)).2 v
    let c := (12*priceC D.q)^2*D.a
    ‖G x-v‖^2≤c*H ∧ hsSq b (fderiv ℝ G x)≤4*c*H := by
  intro G H c
  have hA : 90≤D.A := by have := D.hA; omega
  let I := includeBlock (ι:=Fin d) true
  let α := fun y : X=>twoBlock (e.symm (y,w))
  let M := score (fderiv ℝ (correction D t)) 1
  let U := ContinuousLinearMap.apply ℝ W (I v)
  have hx : ∀ y z,(e.symm (y,z)).1=y := by
    intro y z
    have h := congrArg Prod.fst (hRead (e.symm (y,z)).1 (e.symm (y,z)).2)
    change (e (e.symm (y,z))).1=(e.symm (y,z)).1 at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  obtain ⟨hM,hEq⟩ := V0806InitialInverseConjugacy.inverse_first D t e he hi hRead
  change Differentiable ℝ M at hM
  have hα : Differentiable ℝ α := twoBlock.differentiable.comp
    ((hi.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const w)))
  have hαB : ‖fderiv ℝ α x‖≤2 := path_bound D e hx hPrice x w
  have hI : ‖I.adjoint‖≤1 := by
    rw [adjoint.norm_map]
    apply I.opNorm_le_bound zero_le_one
    intro z
    rw [includeBlock_norm,one_mul]
  have hV : ∀a,G a-v=I.adjoint (M (α a) (I v)) := fun a=>(hEq a w v).symm
  have hG : G=fun a=>I.adjoint (M (α a) (I v))+v :=
    funext fun a=>eq_add_of_sub_eq (hV a)
  let J₀ := (U.comp (fderiv ℝ M (α x))).comp (fderiv ℝ α x)
  have hD : fderiv ℝ G x=I.adjoint.comp J₀ := by
    rw [hG]
    have ht := (U.hasFDerivAt.comp x ((hM (α x)).hasFDerivAt.comp x (hα x).hasFDerivAt))
    have ht' : HasFDerivAt (fun y=>M (α y) (I v)) J₀ x := by
      change HasFDerivAt (fun y=>U (M (α y))) J₀ x
      dsimp only [J₀]
      rw [comp_assoc]
      exact ht
    exact ((I.adjoint.hasFDerivAt.comp x ht').add_const v).fderiv
  obtain ⟨hB₀,hB₁⟩ := VisitStackInitialInverseWeighted.physical_initial_inverse_weighted hA D.k16
    rfl D.cut D.hk D.hU D.hsc D.hlip D.x₀ D.hmode ht (α x)
  have hWt :
      (Real.sqrt (blockReference (fun u=>active D (projectBlock false (α x)) (projectBlock true (α x))
        (WithLp.toLp 2 u)/D.a) (fun j=>I v j)))^2=H/D.a := by
    rw [show α x=twoBlock (x,(e.symm (x,w)).2) from congrArg twoBlock (Prod.ext (hx x w) rfl),
      exact_weight,Real.sq_sqrt (div_nonneg (active_nonneg D x _ v) D.pars.1.le)]
  have hq₀ :
      ‖M (α x) (I v)‖^2≤(12*priceC D.q*D.a)^2*(Real.sqrt
        (blockReference (fun u=>active D (projectBlock false (α x)) (projectBlock true (α x))
          (WithLp.toLp 2 u)/D.a) (fun j=>I v j)))^2 := hB₀ (I v)
  have hq₁ : hsSq b J₀≤‖fderiv ℝ α x‖^2*(12*priceC D.q*D.a)^2*(Real.sqrt
        (blockReference (fun u=>active D (projectBlock false (α x)) (projectBlock true (α x))
          (WithLp.toLp 2 u)/D.a) (fun j=>I v j)))^2 := hB₁ b (fderiv ℝ α x) (I v)
  have hprod : (12*priceC D.q*D.a)^2*(H/D.a)=c*H := by
    dsimp only [c]; field_simp [D.pars.1.ne']
  rw [hWt,hprod] at hq₀
  rw [hWt,mul_assoc,hprod] at hq₁
  rw [hV,hD]
  have hN (u : W) : ‖I.adjoint u‖≤‖u‖ :=
    (I.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hI)
  refine ⟨(pow_le_pow_left₀ (norm_nonneg _) (hN _) 2).trans hq₀,?_⟩
  have hHS : hsSq b (I.adjoint.comp J₀)≤hsSq b J₀ := Finset.sum_le_sum
    (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (hN (J₀ (b j))) 2)
  exact hHS.trans (hq₁.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hαB 2) (mul_nonneg (by dsimp only [c]; positivity [D.pars.1])
      (active_nonneg D x _ v))).trans_eq (by ring)))

/-- Both squared prices for the actual full-array inverse transpose.
The factor 4 in the mixed derivative comes from the two-block map;
the original observed array, including its spare, is held fixed. -/
theorem actual (D : Data d) (k : Fin m) {t : ℝ} (ht : t∈Icc 0 (1/2)) :
    let r : Slots m 0 := .root k
    let hr : r.rows.Nodup := List.nodup_singleton _
    ∃ e : T≃T, let E := chart r hr e
      (∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) ∧
      (∀ y : S,E y=replaceRow (lift (basis k))
        (fun x z=>initialMomentumAt D.frame D.p1 ((2*t,x),z)) y) ∧
      ∀ (x : X) (y u : A) {J : Type} [Fintype J] (b : OrthonormalBasis J ℝ X),
        let R := lift (d:=d) (basis k)
        let H := active D x (e.symm (x,R.adjoint y)).2 (R.adjoint u)
        let c := (12*priceC D.q)^2*D.a
        let G := frozenTranspose E y u
        ‖G x‖^2≤c*H ∧ hsSq b (fderiv ℝ G x)≤4*c*H := by
  intro r hr
  obtain ⟨e,he,hi,_,hEi,_,_,_,hRead,hPrice,hPhys,_⟩ := V0806InitialAmbientJets.actual (h:=0) D k ht
  let E := chart r hr e
  let R := lift (d:=d) (basis k)
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit k)
  let F := fun a z : X=>(e.symm (a,z)).2
  have hF : ContDiff ℝ 3 (fun z : X×X=>F z.1 z.2) := contDiff_snd.comp hi
  have hV (a : X) : Differentiable ℝ (F a) :=
    (hF.differentiable (by norm_num)).comp ((differentiable_const a).prodMk differentiable_id)
  have heq (a : X) (y : A) : (E.symm (a,y)).2=y+R (F a (R.adjoint y)-R.adjoint y) := by
    rw [show R.adjoint y=readBlock k y from V0806SignedAmbientJets.adjoint_read k y]
    rfl
  refine ⟨e,hRead,hPhys,?_⟩
  intro x y u J iJ b R' H c G
  let K := fun a : X=>(fderiv ℝ (fun z : A=>(E.symm (a,z)).2) y).adjoint u
  have hGK : G=fun a=>K a-u := funext fun a=>by
    change (arrayDerivative E.symm (a,y)).adjoint u-u=_
    rw [array_slice E.symm (hEi.differentiable (by norm_num)) a y]
  have hTest := V0806PaddedTranspose.frozen R hR F y u x (fun a=>hV a _)
    (V0806PaddedTranspose.diff_fixed_transpose F hF (R.adjoint y) (R.adjoint u) x) b
  have hEq : (fun a : X=>
      (fderiv ℝ (fun z : A=>z+R (F a (R.adjoint z)-R.adjoint z)) y).adjoint u)=K := by
    funext a
    rw [show (fun z : A=>z+R (F a (R.adjoint z)-R.adjoint z))=
      (fun z : A=>(E.symm (a,z)).2) from funext fun z=>(heq a z).symm]
  have hVal := (congrArg (fun v : A=>‖v-u‖) (congrFun hEq x)).symm.trans hTest.1
  have hHS := hTest.2
  rw [hEq] at hHS
  have h := root_price D ht e he hi hRead hPrice x (R.adjoint y) (R.adjoint u) b
  rw [hGK,fderiv_sub_const]
  change ‖K x-u‖^2≤c*H ∧ _
  rw [hVal,hHS]
  exact h

#print axioms actual
end
end ColdStartV13.V0806InitialActiveTranspose

#assert_standard_axioms ColdStartV13.V0806InitialActiveTranspose.actual
