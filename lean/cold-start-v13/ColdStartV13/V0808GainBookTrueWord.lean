import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeAncestorRows
import ColdStartV13.VisitStackActualReferenceProduct
import ColdStartV13.VisitStackScheduledReference
import ColdStartV13.VisitStackBookAtoms
import ColdStartV13.VisitCoefficientInitialNativeLagRow
import ColdStartV13.VisitCoefficientLocalNativeLag

/-! A source-indexed view of the original Book on true predecessor
words. It retains precisely the old chart/fibre derivatives and
the exact recorded output clocks. It is not a second Book at an
alternate law or coordinate selection. -/
namespace ColdStartV13.V0808GainBookTrueWord
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitStackScaledPath (Program center chart)
open ColdStartV13.VisitStackNativeFibreChart (KnownFibres)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackLocalReferenceFactor (rootDefect pairDefect)
open ColdStartV13.VisitGrid (Clock outIndex tAt θAt out_coords scale)
open ColdStartV13.VisitStackScheduledReference (local_noise_scale)
open ColdStartV13.VisitStackRawRefRegularity (inverse_regular)
open ColdStartV13.ComparisonTableTree (radius radius_bounds radius_output rootRadius)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitAncestralStack (rawTrace rawCenter)
open ColdStartV13.ComparisonPhysicalDraws (Input)
open ColdStartV13.Quadrature (node)
open ColdStartV13.VisitShift (Geometry endpoint radial)
open ColdStartV13.VisitGrid (geometry)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.V0808GainNativeAncestorRows (NativeRows)
open scoped ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "T" => Tape X

/-- Exact thermal word, with every old gain pure output and its
fixed-center correction at the physical node selected in the word. -/
inductive Word (C : Data d) (i : Clock C.p) (μ : Measure X) (h : ℕ) :
    (l : List (Clock C.p))→Radii l.length→Program X l.length→
      (T l.length≃T l.length)→(Fin (l.length+1)→T l.length→ℝ)→Prop
  | nil (f : X×X→X) (θ : X→X≃ᵐX)
      (ht : node ((2^C.p)^2) i/2∈Icc (0:ℝ) (1/2))
      (hθ : ∀ z : X×X,θ z.1 z.2=f z)
      (hM : VisitCoefficientInitialNativeLag.Matches C (node ((2^C.p)^2) i/2) θ)
      (hF : ContDiff ℝ 3 (fun z : X×X=>θ z.1 z.2))
      (hI : ContDiff ℝ 3 (fun z : X×X=>(θ z.1).symm z.2)) :
      Word C i μ h [] .root (.root (node ((2^C.p)^2) i/2) f)
        (extend (Equiv.refl X) id (fun x=>(θ x).toEquiv))
        (fun _ z=>rootDefect μ (node ((2^C.p)^2) i/2) (θ z.1) z.1 z.2)
  | append {l : List (Clock C.p)} {R : Radii l.length} {P : Program X l.length}
      {c : T l.length≃T l.length} {j : Fin (l.length+1)→T l.length→ℝ}
      (W : Word C i μ h l R P c j) (k : Clock C.p)
      (f : X×B→B) (θ : X→B≃ᵐB)
      (hθ : ∀ z : X×B,θ z.1 z.2=f z)
      (hM : ∀ x z,θ x z=z+correction C.frame (radius_bounds C.frame.q_pos C.frame.q_ceil i l).1
        (radius_bounds C.frame.q_pos C.frame.q_ceil i l).2 (boxNode (outIndex k)) x z)
      (hF : ContDiff ℝ 3 (fun z : X×B=>θ z.1 z.2))
      (hI : ContDiff ℝ 3 (fun z : X×B=>(θ z.1).symm z.2))
      (hParent : ∀ (g₁ g₂ : ℝ) (z : Input C.p (h+1) d),
        center P (c (rawTrace g₁ g₂ i z l))=rawCenter C.frame g₁ g₂ i l z) :
      Word C i μ h (k::l)
        (R.append (radius C.q i l) (radius_bounds C.frame.q_pos C.frame.q_ceil i l).1)
        (.block P (radius C.q i l*endpoint (C.q^2)) (radius C.q i l*0) f)
        (extend c (center P) (fun x=>(θ x).toEquiv))
        (Fin.snoc (fun a y=>j a y.1)
          (fun y=>pairDefect μ (radius C.q i l) (endpoint (C.q^2)) 0
            (θ (center P y.1)) (center P y.1) y.2))

theorem chart_eq (C : Data d) (i : Clock C.p) (μ : Measure X)
    {l : List (Clock C.p)} {R : Radii l.length} {P : Program X l.length}
    {c : T l.length≃T l.length} {j : Fin (l.length+1)→T l.length→ℝ}
    (W : Word C i μ h l R P c j) : ∀ y,c y=chart P y := by
  induction W with
  | nil f θ ht hθ hM hF hI =>
    intro y
    exact Prod.ext rfl (hθ y)
  | @append l R P c j W k f θ hθ hM hF hI hParent ih =>
    intro y
    change (c y.1,θ (center P (c y.1)) y.2)=
      (chart P y.1,f (center P (chart P y.1),y.2))
    rw [ih y.1]
    exact Prod.ext rfl (hθ (center P (chart P y.1),y.2))

/-- Forget only the original path labels. This is the stock Book with
the same exact c/J and the actual physical outgoing radius. -/
theorem as_book (C : Data d) (i : Clock C.p) (μ : Measure X)
    {l : List (Clock C.p)} {R : Radii l.length} {P : Program X l.length}
    {c : T l.length≃T l.length} {j : Fin (l.length+1)→T l.length→ℝ}
    (W : Word C i μ h l R P c j) : Book μ R P (radius C.q i l) c j := by
  induction W with
  | nil f θ ht hθ hM hF hI =>
    simpa only [radius,rootRadius,List.length_nil,pow_zero,mul_one] using Book.root _ ht f θ hθ hF hI
  | @append l R P c j W k f θ hθ hM hF hI hParent ih =>
    let r := radius C.q i l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    let g := tAt C.p (C.q^2) (outIndex k)
    let a := θAt C.p (C.q^2) C.L (outIndex k)
    have hGeom : Geometry (C.q^2) C.L g a :=
      geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor (outIndex k)
    have hPos : 0<radial g a := by
      linarith only [hGeom.radial_bounds.2.2.1,sq_pos_of_pos C.frame.q_pos]
    have hD : g^2+a^2<1 := by nlinarith [hGeom.radial_bounds.1,sq_pos_of_pos hPos]
    have ⟨hg,ha⟩ := out_coords C.p1 k (C.q^2) C.L
    change g=endpoint (C.q^2) at hg
    change a=0 at ha
    have hr' : r*noiseScale g a=radius C.q i (k::l) := by
      rw [local_noise_scale]
      exact radius_output C.frame.q_pos C.frame.q_ceil C.p1 i k l
    rw [hg,ha] at hD hr'
    rw [←hr']
    exact Book.append ih (inverse_regular ih) hr.1
      (endpoint (C.q^2)) 0 hD f θ hθ hF hI

/-- Recover the stronger word from the exact constructor tags,
without changing any previously selected primitive or measured chart. -/
theorem actual (C : Data d) (i : Clock C.p) (μ : Measure X)
    {l : List (Clock C.p)} {R : Radii l.length} {P : Program X l.length}
    (N : NativeRows C.frame C.p1 i h l R P) :
    ∃ (c : T l.length≃T l.length) (j : Fin (l.length+1)→T l.length→ℝ),
      Word C i μ h l R P c j := by
  induction N with
  | nil hv f hf hFib =>
    cases hFib with
    | root _ _ e he hF hI =>
      let θ : X→X≃ᵐX := fun x=>⟨e x,
        ((hF.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable,
        ((hI.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable⟩
      let t := node ((2^C.p)^2) i/2
      have ht : t∈Icc (0:ℝ) (1/2) := ⟨by dsimp [t]; linarith [hv.1],by dsimp [t]; linarith [hv.2]⟩
      have hM : VisitCoefficientInitialNativeLag.Matches C t θ := by
        intro x z
        change e x z=_
        rw [he (x,z),show 2*t=node ((2^C.p)^2) i by dsimp [t]; ring]
        exact hf (x,z)
      exact ⟨_,_,.nil f θ ht he hM hF hI⟩
  | @append l R P k N r hr hr1 a b f hf hr₀ ha hb hParent hFib ih =>
    subst r
    subst a
    subst b
    cases hFib with
    | block _ _ _ _ e he hF hI =>
      let θ : X→B≃ᵐB := fun x=>⟨e x,
        ((hF.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable,
        ((hI.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable⟩
      obtain ⟨c,j,hW⟩ := ih
      have hM (x : X) (z : B) : θ x z=z+correction C.frame
          (radius_bounds C.frame.q_pos C.frame.q_ceil i l).1
          (radius_bounds C.frame.q_pos C.frame.q_ceil i l).2 (boxNode (outIndex k)) x z :=
        (he (x,z)).trans (hf (x,z))
      have hP (g₁ g₂ : ℝ) (z : Input C.p (h+1) d) :
          center P (c (rawTrace g₁ g₂ i z l))=rawCenter C.frame g₁ g₂ i l z :=
        (congrArg (center P) (chart_eq C i μ hW _)).trans (hParent g₁ g₂ z)
      simpa only [mul_zero] using
        (show ∃ c j,Word C i μ h (k::l) (R.append (radius C.q i l) hr)
            (.block P (radius C.q i l*endpoint (C.q^2)) (radius C.q i l*0) f) c j from
          ⟨_,_,.append hW k f θ he hM hF hI hP⟩)

#assert_standard_axioms ColdStartV13.V0808GainBookTrueWord.actual
#assert_standard_axioms ColdStartV13.V0808GainBookTrueWord.as_book
end
end ColdStartV13.V0808GainBookTrueWord
