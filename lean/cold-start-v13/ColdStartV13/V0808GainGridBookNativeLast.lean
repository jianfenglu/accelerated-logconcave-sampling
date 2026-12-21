import ColdStartV13.V0808GainGridBookMarkContract
import ColdStartV13.V0808GainPhysicalTapeRead
import ColdStartV13.VisitStackScaledPath

/-! The last right summand of the actual chronological tape, with
the original ambient fderiv restricted by the actual W/G insertion.
This layer has no independent compact draw and no substitute chart. -/
namespace ColdStartV13.V0808GainGridBookNativeLast
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTraceExtension (read_replace)
open ColdStartV13.VisitTriangularTrace (Tape extend nextCenter)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitAncestralStack (rawTrace rawCenter centerRay_eq_raw rayPath_rayAt)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.ComparisonPhysicalDraws (Input)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots atNode rows_nodup)
open ColdStartV13.V0808GainPhysicalTaggedRead (pack_draw chart_ext)
open ColdStartV13.V0808GainGridCompactMark (insertPair)
open ColdStartV13.V0808GainGridPairLog (pairMark)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open scoped BigOperators ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The terminal restriction is the literal legacy rawTail formula,
but reduces on the exact span of the two old labels. -/
theorem raw_tail (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (v : Clock C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (Q : (State d (M C.p h))→L[ℝ]ℝ) :
    let w := atNode i hi l hl
    let s := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
    (Q.comp s.fill).comp (ContinuousLinearMap.inr ℝ ((Tape X l.length)) B)=
      (Q.comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))).comp (insertPair w) := by
  intro w s
  apply ContinuousLinearMap.ext
  intro b
  change Q ((fullSlots i hi l hl.le).fill 0+
    (atom (slot (some (.inl w))) b.1+atom (slot (some (.inr w))) b.2)) =
    Q (0,insertPair w b)
  rw [map_zero,zero_add]
  have hh : atom (slot (some (.inl w))) b.1+atom (slot (some (.inr w))) b.2 =
      (0,insertPair w b) := by
    apply Prod.ext
    · change (0:X)+(0:X)=0
      exact zero_add 0
    · rfl
  exact congrArg (fun a : State d (M C.p h)=>Q a) hh

/-- Restricting the same covector through another left summand does
not change the earlier chart's native prefix restriction. -/
theorem raw_prefix (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (v : Clock C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (Q : (State d (M C.p h))→L[ℝ]ℝ) :
    let s := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
    (Q.comp s.fill).comp (ContinuousLinearMap.inl ℝ ((Tape X l.length)) B)=
      Q.comp (fullSlots i hi l hl.le).fill := by
  intro s
  apply ContinuousLinearMap.ext
  intro a
  let w := atNode i hi l hl
  change Q ((fullSlots i hi l hl.le).fill a+
    (atom (slot (some (.inl w))) (0:X)+atom (slot (some (.inr w))) (0:X))) =
    Q ((fullSlots i hi l hl.le).fill a)
  simp only [map_zero,add_zero]

/-- Transport both native tape coordinates into the existing
chronological center/pair. The hypothesis is the strict prefix
Program identity, not a condition on the output mark. -/
theorem raw_triple (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (v : Clock C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (g₀ h₀ : ℝ) (c : (Tape X l.length)≃(Tape X l.length)) (ctr : (Tape X l.length)→X) (θ : X→B≃ᵐB)
    (hChron : ∀ z : Input C.p (h+1) d,ctr (c (rawTrace g₀ h₀ i z l))=rawCenter C.frame g₀ h₀ i l z)
    (raw : (State d (M C.p h))) :
    let w := atNode i hi l hl
    let s := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
    let e := extend c ctr (fun x=>(θ x).toEquiv)
    let E := chart s (rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)) e
    let y := s.pack (E raw)
    let z := draw g₀ h₀ (pack C.p h d raw)
    (ctr y.1,(e.symm y).2)=(centerRay C.frame g₀ h₀ w.val z,actualW w.val z,actualG g₀ h₀ w.val z) := by
  intro w s e E y z
  have hs := rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)
  have hy : y=e (s.pack raw) := read_replace s.pack s.fill (pack_fill s hs) e raw
  have hraw : (fullSlots i hi l hl.le).pack raw=rawTrace g₀ h₀ i z l :=
    pack_draw i hi l hl.le g₀ h₀ raw
  have h0 : y.1=c ((fullSlots i hi l hl.le).pack raw) := by rw [hy]; rfl
  have h1 : ctr y.1=centerRay C.frame g₀ h₀ w.val z := by
    rw [h0,hraw,hChron z]
    exact (centerRay_eq_raw C.frame g₀ h₀ i l hl.le z).symm
  have h2 : (e.symm y).2=(actualW w.val z,actualG g₀ h₀ w.val z) := by
    let a : (Tape X l.length)×B := s.pack raw
    have hy' : (show (Tape X l.length)×B from y)=e a := hy
    have hInv : e.symm y=a :=
      (congrArg (fun u : (Tape X l.length)×B=>e.symm u) hy').trans (e.symm_apply_apply a)
    have hh := congrArg
      (fun u : ColdStartV13.VisitTerminalAllNodeTape.B C.p h d=>u.2 w)
      (realized g₀ h₀ (pack C.p h d raw))
    exact (congrArg (fun u : (Tape X l.length)×B=>u.2) hInv).trans hh.symm
  exact Prod.ext h1 h2

/-- Exact selected-chart witness used by the legacy Book read. The
observed equality is tested on the original physical tape. -/
theorem chart_same (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (v : Clock C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (g₀ h₀ : ℝ) (c : (Tape X l.length)≃(Tape X l.length)) (ctr : (Tape X l.length)→X)
    (θ : X→B≃ᵐB) (E₀ : (Tape X (l.length+1))≃(Tape X (l.length+1)))
    (hRead : ∀ z : Input C.p (h+1) d,
      E₀ (rawTrace g₀ h₀ i z (v::l)) =
        (extend c ctr (fun x=>(θ x).toEquiv)) (rawTrace g₀ h₀ i z (v::l))) :
    E₀=extend c ctr (fun x=>(θ x).toEquiv) :=
  chart_ext i hi (v::l) (Nat.succ_le_of_lt hl) g₀ h₀ E₀ _ hRead

/-- On the original observed tape the prefix center takes every
ambient value: set each observed momentum to zero. This is why
literal chart equality identifies the fitted fibre globally, including
its center derivative, rather than only along one realized point. -/
theorem center_surjective {n : ℕ} (P : Program X n) : Function.Surjective (center P) := by
  induction P with
  | root a f =>
    intro x
    exact ⟨(x,0),by simp [center]⟩
  | block P a b f ih =>
    intro x
    obtain ⟨y,hy⟩ := ih x
    exact ⟨(y,0,0),by simpa only [center,nextCenter,smul_zero,add_zero] using hy⟩

/-- Extract the true fibre from a single equality of extended charts.
The prefix equality follows from the first component; surjectivity of
its ordinary affine center then identifies every fixed-center block. -/
theorem extend_fibre {n : ℕ} (c c' : (Tape X n)≃(Tape X n)) (P : Program X n)
    (θ θ' : X→B≃ᵐB)
    (he : extend c (center P) (fun x=>(θ x).toEquiv)=
      extend c' (center P) (fun x=>(θ' x).toEquiv)) : c=c' ∧ θ=θ' := by
  have hc : c=c' := by
    apply Equiv.ext
    intro a
    exact congrArg (fun s : (Tape X (n+1))≃(Tape X (n+1))=>(s (a,0)).1) he
  refine ⟨hc,?_⟩
  subst c'
  funext x
  apply MeasurableEquiv.ext
  funext b
  obtain ⟨a,ha⟩ := center_surjective P x
  have hh := congrArg (fun s : (Tape X (n+1))≃(Tape X (n+1))=>(s (c.symm a,b)).2) he
  change θ (center P (c (c.symm a))) b=θ' (center P (c (c.symm a))) b at hh
  simpa only [c.apply_symm_apply,ha] using hh

end
end ColdStartV13.V0808GainGridBookNativeLast
