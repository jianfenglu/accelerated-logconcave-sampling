import ColdStartV13.V0806InitialAmbientJets
import ColdStartV13.VisitTerminalRootPrice
import ColdStartV13.VisitTerminalCenterBudget
import ColdStartV13.VisitTerminalDeltaChart
import ColdStartV13.VisitStackPriceCalculus
import ColdStartV13.VisitChartDivergence

/-! Global first and second derivative control on the literal ambient
initial chart and its inverse, as needed for transporting Gaussian
envelopes. The priced inverse is the inverse of the same chart. -/
namespace ColdStartV13.V0806InitialPricedChart
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitFreshRootHigher
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt primitiveWeight)
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open scoped BigOperators NNReal
noncomputable section

private theorem inverse_priced {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (e : S≃S) (he : Differentiable ℝ e) (hi : Differentiable ℝ e.symm)
    (hI : LipschitzWith 2 e.symm) {M : NNReal}
    (hM : LipschitzWith M (fderiv ℝ e)) : Price (e.symm : S→S) 2 (8*M) := by
  let A := fderiv ℝ (e.symm : S→S)
  let B := (fderiv ℝ (e : S→S)) ∘ e.symm
  have hAB (x : S) : (A x).comp (B x)=ContinuousLinearMap.id ℝ S := by
    change (fderiv ℝ e.symm x).comp (fderiv ℝ e (e.symm x))=ContinuousLinearMap.id ℝ S
    have h := (VisitChartDivergence.pointwise_inverse e he hi (e.symm x)).2
    simpa only [Equiv.apply_symm_apply] using h
  have hBA (x : S) : (B x).comp (A x)=ContinuousLinearMap.id ℝ S := by
    change (fderiv ℝ e (e.symm x)).comp (fderiv ℝ e.symm x)=ContinuousLinearMap.id ℝ S
    have h := (VisitChartDivergence.pointwise_inverse e he hi (e.symm x)).1
    simpa only [Equiv.apply_symm_apply] using h
  have hn (x : S) : ‖A x‖≤2 := norm_fderiv_le_of_lipschitz ℝ hI
  have hB : LipschitzWith (M*2) B := hM.comp hI
  refine ⟨hi,hI,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (A x) (A y)≤_
  rw [dist_eq_norm,dist_eq_norm]
  have h₁ : (A x).comp ((B y).comp (A y))=A x := by rw [hBA,comp_id]
  have h₂ : (A x).comp ((B x).comp (A y))=A y := by rw [←comp_assoc,hAB,id_comp]
  have h := hB.norm_sub_le y x
  change ‖B y-B x‖≤((M*2:NNReal):ℝ)*‖y-x‖ at h
  rw [norm_sub_rev y x] at h
  have hEq : A x-A y=(A x).comp ((B y-B x).comp (A y)) := by
    rw [sub_comp,comp_sub,h₁,h₂]
  rw [hEq]
  calc
    _ ≤ ‖A x‖*‖(B y-B x).comp (A y)‖ := opNorm_comp_le _ _
    _ ≤ 2*(‖B y-B x‖*‖A y‖) :=
      mul_le_mul (hn x) (opNorm_comp_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ 2*((((M*2:NNReal):ℝ)*‖x-y‖)*2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h (hn y) (norm_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by push_cast; ring

variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => Space d×ArraySpace m d

theorem tape_price (D : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (e : (X×X)≃(X×X))
    (hRead : ∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) :
    let b := VisitTerminalBlockPrice.D D.A D.k D.k16
    (b:ℝ)≤1/2 ∧ Price (fun z=>e z-z) b (3*b) ∧
      Price (e : (X×X)→(X×X)) (1+b) (3*b) ∧ LipschitzWith 2 (e.symm : (X×X)→(X×X)) := by
  intro b
  have hA : 90≤D.A := by have := D.hA; omega
  have ht2 : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  let δ := fun y : X×X=>-(∑ j,primitiveWeight D.p D.p1 (2*t) j • D.frame.force (rootRadius D.p j)
    (D.frame.rootSolve y.1 y.2 j))
  have hδ : Price δ b (3*b) :=
    (VisitTerminalRootPrice.raw_root hA D.k16 rfl D.cut D.hk D.hU D.hsc D.hlip D.x₀ D.hmode (2*t) ht2).2
  have hSmall := VisitTerminalCenterBudget.small hA D.k16 rfl D.cut
  have hb : (b:ℝ)≤1/2 := by
    change (b:ℝ)*((D.k:ℝ)+1)≤1/8 at hSmall
    nlinarith only [hSmall,mul_nonneg b.coe_nonneg (show 0≤(D.k:ℝ) by positivity)]
  have heq (z : X×X) : e z-z=(0,δ z) := by
    obtain ⟨x,y⟩ := z
    rw [hRead x y]
    exact Prod.ext (sub_self _) (by
      change initialMomentumAt D.frame D.p1 ((2*t,x),y)-y=δ (x,y)
      unfold initialMomentumAt
      dsimp only [δ]
      abel)
  have h0 : Price (fun _ : X×X=>(0:X)) 0 0 := Price.linear (0:(X×X)→L[ℝ]X) (by simp)
  have hDef : Price (fun z=>e z-z) b (3*b) := by
    rw [funext heq]
    simpa using VisitTerminalTreePrice.pair h0 hδ
  have u : LipschitzWith 2 (e.symm : (X×X)→(X×X)) := VisitTerminalDeltaChart.inv_two e hb hDef.lip
  have hp : Price (e : (X×X)→(X×X)) (1+b) (3*b) := by
    have hId : Price (id:(X×X)→(X×X)) 1 0 :=
      Price.linear (ContinuousLinearMap.id ℝ _) norm_id_le
    have eq : (e : (X×X)→(X×X))=id+(fun z=>e z-z) := by
      funext z; change e z=z+(e z-z); abel
    rw [eq]
    simpa only [zero_add] using hId.add hDef
  exact ⟨hb,hDef,hp,u⟩

/-- The native primitive second-derivative bound applies on the same
chart determined by the physical momentum identity. It also controls
the actual ambient inverse rather than an independently chosen chart. -/
theorem priced (D : Data d) (k : Fin m) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (e : (X×X)≃(X×X)) (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hRead : ∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) :
    let r : Slots m 0 := .root k
    let hr : r.rows.Nodup := List.nodup_singleton _
    let E := chart r hr e
    Priced E ∧ Priced E.symm := by
  intro r hr E
  obtain ⟨_,_,hp,u⟩ := tape_price D ht e hRead
  have hpi := inverse_priced e (he.differentiable (by norm_num)) (hi.differentiable (by norm_num)) u hp.dlip
  exact parallel_priced r.pack r.fill (pack_fill r hr) e ⟨_,_,hp⟩ ⟨_,_,hpi⟩

theorem numeric (D : Data d) (k : Fin m) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (e : (X×X)≃(X×X)) (he : ContDiff ℝ 3 e)
    (hRead : ∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) :
    let r : Slots m 0 := .root k
    let hr : r.rows.Nodup := List.nodup_singleton _
    let E := chart r hr e
    LipschitzWith 2 E.symm ∧ ∀ z,‖fderiv ℝ (fderiv ℝ E) z‖≤3/2 := by
  intro r hr E
  let R := lift (d:=d) (basis k)
  let P : S→L[ℝ](X×X) := r.pack
  let I : (X×X)→L[ℝ]S := r.fill
  let b := VisitTerminalBlockPrice.D D.A D.k D.k16
  have hR := (R.norm_map_iff_adjoint_comp_self).2 (lift_isometry _ (basis_unit k))
  have hR' : ‖R.adjoint‖≤1 := by
    rw [adjoint.norm_map]
    apply R.opNorm_le_bound zero_le_one
    intro x
    rw [hR,one_mul]
  have hP : ‖P‖≤1 := by
    apply P.opNorm_le_bound zero_le_one
    intro y
    change max ‖y.1‖ ‖readBlock k y.2‖≤1*‖y‖
    rw [one_mul,←V0806SignedAmbientJets.adjoint_read k y.2]
    exact max_le (norm_fst_le y) (((R.adjoint.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hR')).trans (norm_snd_le y))
  have hI : ‖I‖≤1 := by
    apply I.opNorm_le_bound zero_le_one
    intro y
    change max ‖y.1‖ ‖R y.2‖≤1*‖y‖
    rw [hR,one_mul]
    exact max_le (norm_fst_le y) (norm_snd_le y)
  obtain ⟨hb,hD,_,_⟩ := tape_price D ht e hRead
  have heq : (fun y : S=>E y-y)=I ∘ (fun y=>e y-y) ∘ P := by
    funext y
    change y+I (e (P y)-P y)-y=I (e (P y)-P y)
    abel
  have hδ : Price (fun y : S=>E y-y) b (3*b) := by
    rw [heq]
    simpa using (Price.linear I (L:=1) (by simpa using hI)).comp
      (hD.comp (Price.linear P (L:=1) (by simpa using hP)))
  refine ⟨VisitTerminalDeltaChart.inv_two E hb hδ.lip,?_⟩
  have hId : Price (id:S→S) 1 0 := Price.linear (ContinuousLinearMap.id ℝ _) norm_id_le
  have hE : Price (E : S→S) (1+b) (3*b) := by
    rw [show (E : S→S)=id+(fun y=>E y-y) from funext fun y=>by change E y=y+(E y-y); abel]
    simpa only [zero_add] using hId.add hδ
  have hS : ContDiff ℝ 3 E := VisitTraceExtension.replace_jets P I e he
  intro y
  have hd := ((hS.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt.le_of_lipschitz hE.dlip
  change ‖fderiv ℝ (fderiv ℝ E) y‖≤3*(b:ℝ) at hd
  exact hd.trans (by linarith only [hb])

#print axioms priced
#print axioms numeric
end
end ColdStartV13.V0806InitialPricedChart

#assert_standard_axioms ColdStartV13.V0806InitialPricedChart.priced
#assert_standard_axioms ColdStartV13.V0806InitialPricedChart.numeric
