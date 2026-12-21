import ColdStartV13.V0806RawTraceRealization
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.StandardAxiomAudit

/-! Exact support of the value and frozen mixed derivatives on a genuine
signed chronological chart. The array may include arbitrarily many other
branches; both derivatives are identically zero on the omitted rows of
the displacement. This includes the spare whenever it is not traced. -/
namespace ColdStartV13.V0806SignedAmbientJets
open ContinuousLinearMap Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint)
noncomputable section

variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => X×A

private theorem derivative_read (f : S→S) (k : Fin m) (hf : Differentiable ℝ f)
    (h : ∀y,peek k (f y)=peek k y) (y v : S) :
    peek k (fderiv ℝ f y v)=peek k v := by
  have hD := (peek k).hasFDerivAt.comp y (hf y).hasFDerivAt
  rw [show (peek k : S→L[ℝ]X) ∘ f = (peek k : S→X) from funext h] at hD
  exact DFunLike.congr_fun (hD.fderiv.symm.trans (peek k).hasFDerivAt.fderiv) v

/-- Array slot of the tested defect at fixed observed array (the same
continuous-linear array block as VisitNativeChronologicalBridge.dArray). -/
def frozen (E : S≃S) (y v : A) (x : X) : A :=
  (fderiv ℝ E (E.symm (x,y)) (0,v)).2-v

theorem frozen_diff (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (y v : A) : Differentiable ℝ (frozen E y v) := by
  let P := ContinuousLinearMap.apply ℝ S ((0,v):S)
  let J := ContinuousLinearMap.snd ℝ X A
  have hα : Differentiable ℝ (fun x : X=>E.symm (x,y)) :=
    (hI.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const y))
  exact (J.differentiable.comp (P.differentiable.comp
    (((hE.fderiv_right (m:=1) (by norm_num)).differentiable_one).comp hα))).sub_const v

def Support (r : Slots m n) (E : S≃S) : Prop :=
  ∀ k, k∉r.rows →
    (∀y v : S,peek k (fderiv ℝ E y v)=peek k v ∧
      peek k (fderiv ℝ E.symm y v)=peek k v) ∧
    (∀ (y v : A) (x a : X),
      readBlock k (frozen E y v x)=0 ∧ readBlock k (fderiv ℝ (frozen E y v) x a)=0)

theorem support (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm) : Support r (chart r hr e) := by
  let E := chart r hr e
  obtain ⟨hE,hI⟩ := VisitTraceExtension.parallelChart_jets r.pack r.fill
    (pack_fill r hr) e he hi
  intro k hk
  have h₁ := derivative_read E k (hE.differentiable (by norm_num))
    (fun y=>(chart_off r hr e k hk y).1)
  have h₂ := derivative_read E.symm k (hI.differentiable (by norm_num))
    (fun y=>(chart_off r hr e k hk y).2)
  have hF (y v : A) (x : X) : readBlock k (frozen E y v x)=0 := by
    unfold frozen
    rw [map_sub]
    exact sub_eq_zero.mpr (h₁ (E.symm (x,y)) (0,v))
  refine ⟨fun y v=>⟨h₁ y v,h₂ y v⟩,fun y v x a=>⟨hF y v x,?_⟩⟩
  have hd := (readBlock k : A→L[ℝ]X).hasFDerivAt.comp x
    ((frozen_diff E hE hI y v x).hasFDerivAt)
  rw [show (readBlock k : A→L[ℝ]X) ∘ frozen E y v = fun _ : X=>(0:X) from funext (hF y v)] at hd
  exact DFunLike.congr_fun (hd.fderiv.symm.trans (hasFDerivAt_const (𝕜:=ℝ) (0:X) x).fderiv) a

/-- An input tangent supported in an omitted physical row is unchanged,
and creates no tangent at all in any other row. -/
theorem derivative_atom (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (he : Differentiable ℝ e) (k : Fin m) (hk : k∉r.rows) (y : S) (v : X) :
    fderiv ℝ (chart r hr e) y (atom k v)=atom k v := by
  let P := r.pack (d:=d)
  let F := r.fill (d:=d)
  have hd : HasFDerivAt (chart r hr e)
      (ContinuousLinearMap.id ℝ S+F.comp ((fderiv ℝ e (P y)).comp P-P)) y :=
    (hasFDerivAt_id y).add (F.hasFDerivAt.comp y
      (((he (P y)).hasFDerivAt.comp y P.hasFDerivAt).sub P.hasFDerivAt))
  have hp : P (atom k v)=0 := pack_atom_zero r k hk v
  rw [hd.fderiv,add_apply,id_apply,comp_apply,sub_apply,comp_apply,hp,map_zero,sub_zero,map_zero,add_zero]

def arrayDerivative (E : S≃S) (y : S) : A→L[ℝ]A :=
  (ContinuousLinearMap.snd ℝ X A).comp
    ((fderiv ℝ E y).comp (ContinuousLinearMap.inr ℝ X A))

def frozenTranspose (E : S≃S) (y v : A) (x : X) : A :=
  (arrayDerivative E.symm (x,y)).adjoint v-v

theorem adjoint_read (j : Fin m) (w : A) :
    (lift (basis j)).adjoint w=readBlock j w := by
  ext i
  rw [basis_adjoint,readBlock_apply]

/-- In the actual inverse transpose, any covector on an unchanged part
of the physical array is unchanged in that row. No reciprocal radii or
dimension factors are used, and the test covector is otherwise arbitrary. -/
theorem transpose_off (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (hi : Differentiable ℝ e.symm) (k : Fin m) (hk : k∉r.rows) (y v : A) (x : X) :
    readBlock k (frozenTranspose (chart r hr e) y v x)=0 := by
  let U := lift (d:=d) (basis k)
  let M := arrayDerivative (chart r hr e).symm (x,y)
  have hU : M.comp U=U := by
    ext1 z
    exact congrArg Prod.snd (derivative_atom r hr e.symm hi k hk (x,y) z)
  have hh (z : A) : readBlock k z=U.adjoint z := (adjoint_read k z).symm
  change readBlock k (M.adjoint v-v)=0
  rw [hh,map_sub,←comp_apply,←adjoint_comp,hU,sub_self]

theorem transpose_diff (E : S≃S) (hI : ContDiff ℝ 3 E.symm)
    (y v : A) : Differentiable ℝ (frozenTranspose E y v) := by
  let I := ContinuousLinearMap.inr ℝ X A
  let P := ContinuousLinearMap.snd ℝ X A
  let G := ((compL ℝ A S A) P).comp ((compL ℝ A S S).flip I)
  let T := (adjoint.toContinuousLinearEquiv : (A→L[ℝ]A)≃L[ℝ](A→L[ℝ]A)).toContinuousLinearMap
  let W := ContinuousLinearMap.apply ℝ A v
  have hS : Differentiable ℝ (fun x : X=>(x,y)) :=
    differentiable_id.prodMk (differentiable_const y)
  exact (W.differentiable.comp (T.differentiable.comp (G.differentiable.comp
    (((hI.fderiv_right (m:=1) (by norm_num)).differentiable_one).comp hS)))).sub_const v

theorem transpose_deriv_off (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (hI : ContDiff ℝ 3 e.symm) (k : Fin m) (hk : k∉r.rows) (y v : A) (x u : X) :
    readBlock k (fderiv ℝ (frozenTranspose (chart r hr e) y v) x u)=0 := by
  let E := chart r hr e
  have hE : ContDiff ℝ 3 E.symm := VisitTraceExtension.replace_jets r.pack r.fill e.symm hI
  have hd := (readBlock k : A→L[ℝ]X).hasFDerivAt.comp x ((transpose_diff E hE y v x).hasFDerivAt)
  rw [show (readBlock k : A→L[ℝ]X) ∘ frozenTranspose E y v = fun _ : X=>(0:X)
    from funext (transpose_off r hr e (hI.differentiable (by norm_num)) k hk y v)] at hd
  exact DFunLike.congr_fun (hd.fderiv.symm.trans (hasFDerivAt_const (𝕜:=ℝ) (0:X) x).fderiv) u

def TransposeSupport (r : Slots m n) (E : S≃S) : Prop :=
  ∀ k, k∉r.rows → ∀ (y v : A) (x u : X),
    readBlock k (frozenTranspose E y v x)=0 ∧
    readBlock k (fderiv ℝ (frozenTranspose E y v) x u)=0

theorem transpose_support (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (hI : ContDiff ℝ 3 e.symm) : TransposeSupport r (chart r hr e) :=
  fun k hk y v x u=>⟨transpose_off r hr e (hI.differentiable (by norm_num)) k hk y v x,
    transpose_deriv_off r hr e hI k hk y v x u⟩

/-- For the same literal signed endpoint, the chosen actual chart both
reads the true chronological tape and has no value/mixed derivative
contribution on any untouched physical row. Its fixed-observation inverse
transpose and its position derivative have the same support property. -/
theorem actual (D : Data d) {h : ℕ}
    (i j : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length+1≤h) (u : UBox)
    (r : Slots m (l.length+1)) (hr : r.rows.Nodup) :
    let w := rayAt i l (Nat.le_of_succ_le hl)
    ∃ e : Tape X (l.length+1)≃Tape X (l.length+1),
      let E := chart r hr e
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ Support r E ∧ TransposeSupport r E ∧
      (∀ a b (z : Input D.p (h+1) d) (y : S),
        E (write r y (rawTrace a b i z (j::l))) =
          write r y (obsTrace D.frame D.p1 a b i z l (Nat.le_of_succ_le hl),
            actualLocalReadout D.frame a b w u z)) ∧
      ∀ C : S≃S, (∀ (z : Input D.p (h+1) d) (y : S),
        C (write r y (rawTrace 0 0 i z (j::l))) =
          write r y (obsTrace D.frame D.p1 0 0 i z l (Nat.le_of_succ_le hl),
            actualLocalReadout D.frame 0 0 w u z)) → C=E := by
  intro w
  have hA : 90≤D.A := by have := D.hA; omega
  obtain ⟨e,hE,hI,hRead⟩ := actual_endpoint_stack hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode
    h i l (Nat.le_of_succ_le hl) u
  obtain ⟨hs,hti⟩ := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e hE hI
  have read_actual (a b : ℝ) (z : Input D.p (h+1) d) (y : S) :
      chart r hr e (write r y (rawTrace a b i z (j::l))) =
        write r y (obsTrace D.frame D.p1 a b i z l (Nat.le_of_succ_le hl),
          actualLocalReadout D.frame a b w u z) := by
    refine (chart_write r hr e y _).trans ?_
    exact congrArg (write r y) ((congrArg e (V0806RawTraceRealization.input_pair i j l hl a b z)).trans (hRead a b z))
  refine ⟨e,hs,hti,support r hr e hE hI,transpose_support r hr e hI,read_actual,?_⟩
  intro C hC
  exact V0806RawTraceRealization.unique_ambient_chart i j hi l hl 0 0 r C (chart r hr e)
    (fun z y=>(hC z y).trans (read_actual 0 0 z y).symm)

#print axioms support
#print axioms transpose_off
#print axioms transpose_deriv_off
#print axioms actual
end
end ColdStartV13.V0806SignedAmbientJets

#assert_standard_axioms ColdStartV13.V0806RawTraceRealization.unique_ambient_chart
#assert_standard_axioms ColdStartV13.V0806SignedAmbientJets.actual
