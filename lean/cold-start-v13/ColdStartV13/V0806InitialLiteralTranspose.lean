import ColdStartV13.V0806InitialCurvatureStability
import ColdStartV13.VisitLiteralTimeVelocity

/-! Literal fixed-observation transpose and its derivative for the actual
continuous chart.  Its input point in the curvature weight is obtained by
taking the inverse on the original ambient array before reading its root. -/
namespace ColdStartV13.V0806InitialLiteralTranspose
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.V0806SignedAmbientJets (arrayDerivative frozenTranspose adjoint_read)
open ColdStartV13.V0806InitialCurvatureStability (H)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitGramGeometry (hsSq)
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

theorem actual (C : Data d) (k : Fin m) {t : ℝ} (ht : t∈Icc 0 (1/2)) (E : S≃S)
    (he : ∀y,E y=chartT C.frame C.p1 (lift (basis k)) (t,y)) :
    ∀ (x : X) (w z : A) {J : Type} [Fintype J] (b : OrthonormalBasis J ℝ X),
      let R := lift (d:=d) (basis k)
      let K := fun a : X=>(fderiv ℝ (fun v : A=>(E.symm (a,v)).2) w).adjoint z
      let Q := H C x (R.adjoint (E.symm (x,w)).2)
      let u := R.adjoint z
      ‖K x-z‖^2≤(12*priceC C.q)^2*C.a*Q u u ∧
      hsSq b (fderiv ℝ K x)≤4*((12*priceC C.q)^2*C.a)*Q u u ∧
      Q (R.adjoint (K x)) (R.adjoint (K x))≤4*Q u u := by
  let r : Slots m 0 := .root k
  let hr : r.rows.Nodup := List.nodup_singleton _
  obtain ⟨e,hRead,hPhys,hPrice⟩ := V0806InitialCurvatureStability.actual C k ht
  let T := chart r hr e
  have hE : T=E := Equiv.ext (fun y=>(hPhys y).trans (he y).symm)
  subst E
  obtain ⟨e',_,_,_,hEi,_,_,_,hRead',_,_,_⟩ := V0806InitialAmbientJets.actual (h:=0) C k ht
  have eq : e'=e := by
    apply Equiv.ext; rintro ⟨x,z⟩
    exact (hRead' x z).trans (hRead x z).symm
  subst e'
  intro x w z J iJ b R K Q u
  have hPack := VisitTraceExtension.read_replace r.pack r.fill (VisitNativeTraceRead.pack_fill r hr)
    e.symm (x,w)
  change r.pack (T.symm (x,w))=e.symm (r.pack (x,w)) at hPack
  have hroot : R.adjoint (T.symm (x,w)).2=(e.symm (x,R.adjoint w)).2 := by
    rw [adjoint_read k w,adjoint_read k (T.symm (x,w)).2]
    exact congrArg Prod.snd hPack
  have hd (v : X) : arrayDerivative T.symm (v,w)=fderiv ℝ (fun a : A=>(T.symm (v,a)).2) w :=
    (((snd ℝ X A).hasFDerivAt.comp w (((hEi.differentiable (by norm_num)) (v,w)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) v w))).fderiv).symm
  have hG : frozenTranspose T w z=fun v=>K v-z := by
    funext v
    change (arrayDerivative T.symm (v,w)).adjoint z-z=_
    rw [hd]
  have h := hPrice x w z b
  dsimp only at h
  change ‖frozenTranspose T w z x‖^2≤_*H C x _ u u ∧
    hsSq b (fderiv ℝ (frozenTranspose T w z) x)≤_*H C x _ u u ∧
    H C x _ (R.adjoint ((arrayDerivative T.symm (x,w)).adjoint z))
      (R.adjoint ((arrayDerivative T.symm (x,w)).adjoint z))≤4*H C x _ u u at h
  rw [hG,fderiv_sub_const,←hroot,hd] at h
  exact h

#print axioms actual
end
end ColdStartV13.V0806InitialLiteralTranspose

#assert_standard_axioms ColdStartV13.V0806InitialLiteralTranspose.actual
