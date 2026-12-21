import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarNoDirect
import ColdStartV13.V0808GainLiteralRootBook
import ColdStartV13.VisitActualAngularMixed

/-! No-reduction uses the original wide measure and the original spare.
The full-tree and half-clock charts agree on the three kept reads, not
on the unused native gain rows. -/
namespace ColdStartV13.V0808GainStarZeroRootRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (Slots peek)
open ColdStartV13.VisitNativeTraceReinsertion (read_write)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select select_root select_cast body)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientPhysicalPath (full)
open ColdStartV13.V0808UniformGainColumn (uniformRetained scaledReduction)
open ColdStartV13.V0808GainNativeTangents (compactPath)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitGainNativeSpare (momentum)
open ColdStartV13.VisitActualAngularMixed (Z)
open scoped BigOperators Gradient
noncomputable section

variable {d h p : ℕ}
local notation "X" => Space d
local notation "S" => State d (M p h)
local notation "rootRow" => slot (p:=p) (h:=h) none
local notation "sp" => Fin.last (physicalCount p h+size p h)
local notation "K" => (X×X)×X

def kept (r a : Fin (M p h)) : S →L[ℝ] K :=
  ((ContinuousLinearMap.fst ℝ X (ArraySpace (M p h) d)).prod (peek r)).prod (peek a)

def zeroScale : Icc (0:ℝ) 1 := ⟨0,by norm_num,by norm_num⟩

theorem zero_off (ζ : Reduction p (h+1)) (s q : ℝ)
    (j : Fin (M p h)) (hj : j≠rootRow) (hs : j≠sp) :
    compactPath q (uniformRetained ζ s) 0 j=0 := by
  revert hj hs
  refine Fin.lastCases ?_ (fun a ha _=>?_) j
  · intro _ hne
    exact (hne rfl).elim
  · have hn : body (p:=p) (h:=h) a≠0 := by
      intro h0
      apply ha
      apply (select (p:=p) (h:=h)).injective
      rw [select_cast,h0,select_root]
      exact Fin.ext rfl
    have hzero (i : Fin (Total p (h+1))) (hi : i≠0) : uniformRetained ζ s 0 i=0 := by
      revert hi
      refine Fin.cases ?_ (fun k _=>?_) i
      · intro hn
        exact (hn rfl).elim
      · simp only [uniformRetained,Fin.cases_succ,zero_mul]
    rw [compactPath,select_cast,full,Fin.lastCases_castSucc,hzero _ hn,zero_div]

theorem actual_off (hg : 1≤p) (ζ : Reduction p (h+1)) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (j : Fin (M p h)) (hj : j≠rootRow) (ha : j≠sp) :
    column (scaledReduction ζ zeroScale) s q j=0 := by
  have he := (V0808GainNativeTangents.auxiliary hg ζ hs hq zeroScale).2.1
  rw [←he]
  exact zero_off ζ s q j hj ha

private theorem book_root_read {μ : Measure X} {t ρ : ℝ} {b : X×X→X}
    {e : Tape X 0≃Tape X 0} {J : Fin 1→Tape X 0→ℝ}
    (hJ : VisitStackActualReferenceProduct.Book μ
      (VisitStackScaleConjugacy.Radii.root) (.root t b) ρ e J) :
    ∀z : Tape X 0,(e z).2=b z := by
  cases hJ with
  | root _ _ _ _ hθ _ _ => exact hθ

theorem root_read (C : Data d) (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (hm : RootMaterial C E c (1/2)) (x : State d (M C.p h)) :
    peek (slot (p:=C.p) (h:=h) none) (E x)=
      initialMomentumAt C.frame C.p1 ((1,x.1),peek (slot (p:=C.p) (h:=h) none) x) := by
  obtain ⟨b,e,rfl,_,_,_,hb,_,hBook⟩ := hm
  obtain ⟨J,hJ⟩ := hBook (Measure.dirac (0:X))
  let k := slot (p:=C.p) (h:=h) none
  let r : Slots (M C.p h) 0 := .root k
  let hr : r.rows.Nodup := List.nodup_singleton _
  have he : ∀z : Tape X 0,(e z).2=b z := book_root_read hJ
  change peek k (VisitNativeTraceReinsertion.chart r hr e x)=
    initialMomentumAt C.frame C.p1 ((1,x.1),peek k x)
  calc
    _=(e (r.pack x)).2 :=
      congrArg (fun z : Tape X 0=>z.2) (read_write r hr x (e (r.pack x)))
    _=b (r.pack x) := he _
    _=_ := by
      change b (x.1,peek k x)=initialMomentumAt C.frame C.p1 ((1,x.1),peek k x)
      rw [hb]
      simp only [initialMomentumAt,show 2*(1/2:ℝ)=1 by norm_num]

theorem observed_kept (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction p (h+1)) (s q : ℝ) (E₁ E₂ : S≃S)
    (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    (hX : ∀x,(E₁ x).1=(E₂ x).1)
    (hRoot : ∀x,peek rootRow (E₁ x)=peek rootRow (E₂ x))
    (hSp : ∀x,peek sp (E₁ x)=peek sp (E₂ x)) :
    (observed Λ ζ s q rfl E₁).map (kept (d:=d) rootRow sp)=
      (observed Λ ζ s q rfl E₂).map (kept (d:=d) rootRow sp) := by
  rw [observed,observed,Measure.map_map (kept rootRow sp).continuous.measurable
    (hE₁.comp (measurable_take rfl)),Measure.map_map (kept rootRow sp).continuous.measurable
    (hE₂.comp (measurable_take rfl))]
  congr 1
  funext z
  let y := take (grid:=p) (h:=h) rfl z
  exact Prod.ext (Prod.ext (hX y) (hRoot y)) (hSp y)

theorem actual_observed_kept (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p (h+1)) (s q : ℝ)
    (E₁ E₂ : State d (M C.p h)≃State d (M C.p h)) (c₁ c₂ : Fin (M C.p h)→ℝ)
    (hm₁ : StarMaterial C H E₁ c₁) (hm₂ : RootMaterial C E₂ c₂ (1/2))
    (hE₁ : Measurable E₁) (hE₂ : Measurable E₂)
    (hX₁ : ∀x,(E₁ x).1=x.1) (hX₂ : ∀x,(E₂ x).1=x.1)
    (hSp₁ : ∀x,peek (Fin.last (physicalCount C.p h+size C.p h)) (E₁ x)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) x)
    (hSp₂ : ∀x,peek (Fin.last (physicalCount C.p h+size C.p h)) (E₂ x)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) x) :
    let k := kept (d:=d) (slot (p:=C.p) (h:=h) none) (Fin.last (physicalCount C.p h+size C.p h))
    (observed Λ (scaledReduction ζ zeroScale) s q rfl E₁).map k=
      (observed Λ (scaledReduction ζ zeroScale) s q rfl E₂).map k := by
  intro k
  apply observed_kept Λ (scaledReduction ζ zeroScale) s q E₁ E₂ hE₁ hE₂
    (fun x=>(hX₁ x).trans (hX₂ x).symm) ?_ (fun x=>(hSp₁ x).trans (hSp₂ x).symm)
  intro x
  exact (V0808GainStarNoDirect.root_read C H E₁ c₁ hm₁ x).trans (root_read C E₂ c₂ hm₂ x).symm

theorem adjoint_kept (b : Fin (M p h)→ℝ) (hB : ∀ j,j≠rootRow→j≠sp→b j=0) (x : S) :
    (lift b).adjoint x.2=b rootRow • peek rootRow x+b sp • peek sp x := by
  have hne : rootRow≠sp := not_spare none
  ext i
  simp only [adjoint_apply_coord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change (∑ j,b j*x.2 (j,i))=b rootRow*x.2 (rootRow,i)+b sp*x.2 (sp,i)
  have hTerm (j : Fin (M p h)) : b j*x.2 (j,i)=
      (if j=rootRow then b j*x.2 (j,i) else 0)+(if j=sp then b j*x.2 (j,i) else 0) := by
    by_cases hj : j=rootRow
    · subst j
      simp [hne]
    · by_cases hjs : j=sp
      · subst j
        simp [Ne.symm hne]
      · simp [hj,hjs,hB j hj hjs]
  calc
    _ = ∑ j,((if j=rootRow then b j*x.2 (j,i) else 0)+(if j=sp then b j*x.2 (j,i) else 0)) :=
      Finset.sum_congr rfl (fun j _=>hTerm j)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      have hrSum (a : Fin (M p h)) :
          (∑ j,if j=a then b j*x.2 (j,i) else 0)=b a*x.2 (a,i) :=
        Fintype.sum_ite_eq' a (fun j=>b j*x.2 (j,i))
      rw [hrSum rootRow,hrSum sp]

def markFun (b : Fin (M p h)→ℝ) (k : Joint X→ℝ) (e : X×X≃X×X) : K→X :=
  fun u=>gradient (fun t=>mid k ((e.symm u.1).1,t))
    (b rootRow • (e.symm u.1).2+b sp • u.2)

/-- Factor the exact selected angular mark through the observed three-read
projection. The kept inverse is the original one-row chart inverse. -/
theorem mark (b : Fin (M p h)→ℝ) (hB : ∀ j,j≠rootRow→j≠sp→b j=0)
    (k : Joint X→ℝ) (e : X×X≃X×X) (E : S≃S)
    (hE : ∀ x,((E x).1,peek rootRow (E x))=e (x.1,peek rootRow x))
    (hSp : ∀ x,peek sp (E x)=peek sp x) (y : S) :
    Z k b E y=markFun b k e (kept rootRow sp y) := by
  have hRead := congrArg e.symm (hE (E.symm y))
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hRead
  have hA : (e.symm (y.1,peek rootRow y)).1=(E.symm y).1 := congrArg Prod.fst hRead
  have hB' : (e.symm (y.1,peek rootRow y)).2=peek rootRow (E.symm y) := congrArg Prod.snd hRead
  have hs := hSp (E.symm y)
  rw [Equiv.apply_symm_apply] at hs
  change gradient (fun t=>mid k ((E.symm y).1,t)) ((lift b).adjoint (E.symm y).2)=
    gradient (fun t=>mid k ((e.symm (y.1,peek rootRow y)).1,t))
      (b rootRow • (e.symm (y.1,peek rootRow y)).2+b sp • peek sp y)
  rw [adjoint_kept b hB,←hA,←hB',←hs]

end
end ColdStartV13.V0808GainStarZeroRootRead
#assert_standard_axioms ColdStartV13.V0808GainStarZeroRootRead.actual_off
#assert_standard_axioms ColdStartV13.V0808GainStarZeroRootRead.actual_observed_kept
#assert_standard_axioms ColdStartV13.V0808GainStarZeroRootRead.mark
#print axioms ColdStartV13.V0808GainStarZeroRootRead.actual_observed_kept
