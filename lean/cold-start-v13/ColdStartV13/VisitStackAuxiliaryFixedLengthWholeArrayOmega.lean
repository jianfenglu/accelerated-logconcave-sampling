import ColdStartV13.VisitCoefficientOriginalOmegaBank
import ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors
import ColdStartV13.VisitStackAuxiliaryFixedLengthBankIdentity
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaW

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega
open Set Finset Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientOriginalOmegaBank (field)
open ColdStartV13.VisitCoefficientWeightedTable (billRows weighted)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors (rootPay deltaPay localPay)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitStackAuxiliaryBPActualRowView (localView)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" d:max => Space d
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

def row (C : Data d) (H : C.H=h+1) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (j : Bool ⊕ (N C.p h×Fin 3)) : ℝ→Space d→ℝ→ℝ≥0∞ :=
  j.elim (fun b=>if b then deltaEnergy C t Λ ζ else scoreEnergy C t Λ ζ)
    (fun w=>energy C u (root C w.1) (branch C H w.1) false (field w.2) Λ ζ 1)

def costs (C : Data d) (H : C.H=h+1) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s p : ℝ) (y : Space d×(A C)) :=
  rootPay C t Λ ζ s p y+deltaPay C t Λ ζ s p y+
    ∑ w,(localPay C H u Λ ζ s p w false .lag y+
      localPay C H u Λ ζ s p w false .vel y+
      localPay C H u Λ ζ s p w false .residual y)

def measureCost (C : Data d) (H : C.H=h+1) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (E : State d (M C.p h)≃State d (M C.p h)) (s p : ℝ)
    (L W : State d (M C.p h)→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y,L (E (take H y))+W (E (take H y))+costs C H t u Λ ζ s p y
    ∂wide Λ ζ s p

/-- Fixed-parameter splitting of the original array estimate. Both
observed costs see the identical selected E and old retained tape;
the physical error bank is on that same tape before restriction. -/
theorem at_length (C : Data d) (H : C.H=h+1) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Set.Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm)
    (P Q : ℝ≥0∞) (hP : P≠⊤) (hQ : Q≠⊤) (L W : State d (M C.p h)→ℝ≥0∞)
    (hL : Measurable L) (hW : Measurable W)
    (g₁ g₂ : ℝ) (θ₀ : (X d)→(X d)≃ᵐ(X d)) (hθ₀ : VisitCoefficientInitialNativeLag.Matches C t θ₀)
    (θ : N C.p h→(X d)→((X d)×(X d))≃ᵐ((X d)×(X d)))
    (hθ : ∀ w,let i := root C w
      let a := branch C H w
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
      VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w))
    (J : (X d)→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint (X d)→ℝ)
    (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (X d))) k)
    (hLGeom : let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
      let m₀ := rootView C t E θ₀ (rel J k b)
      let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J k b)
      ∀ y,L y≤P*(ENNReal.ofReal (‖m₀ (pack y)‖^2)+∑w,ENNReal.ofReal (‖m w (pack y)‖^2)))
    (hWGeom : ∀ᵐ x ∂Λ.fst,∀ y : A C,
      W (E (take H (x,y)))≤Q*weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y)) :
    measureCost C H t u Λ ζ E s p L W≤(P+1)*
      (∑j,∫⁻ x,row C H t u Λ ζ j s x p ∂Λ.fst)+
      Q*(∫⁻ x,billRows C t u (Λ.condKernel x) x ζ s p ∂Λ.fst) := by
  let S := State d (M C.p h)
  let Z := wide Λ ζ s p
  let R := observed Λ ζ s p H E
  let T := (⇑E : S→S) ∘ take (grid:=C.p) (d:=d) H
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let m₀ := rootView C t E θ₀ (rel J k b)
  let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J k b)
  let F := fun y : S=>ENNReal.ofReal (‖m₀ (pack y)‖^2)+∑w,ENNReal.ofReal (‖m w (pack y)‖^2)
  let A₀ := ∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst
  let A₁ := ∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst
  let A₂ := fun (w : N C.p h) f=>∫⁻ x,energy C u (root C w) (branch C H w) false f Λ ζ 1 s x p ∂Λ.fst
  let B := A₀+A₁+∑w,(A₂ w .lag+A₂ w .vel+A₂ w .residual)
  let B_L := A₀+∑w,A₂ w .lag
  let B_W := ∫⁻ x,billRows C t u (Λ.condKernel x) x ζ s p ∂Λ.fst
  have hT : Measurable T := hE.measurable.comp (measurable_take H)
  have hLm : Measurable (fun z : Space d×(A C)=>L (T z)) := hL.comp hT
  have hWm : Measurable (fun z : Space d×(A C)=>W (T z)) := hW.comp hT
  have hOm (G : S→ℝ≥0∞) (hG : Measurable G) :
      (∫⁻ z,G (T z) ∂Z)=∫⁻ y,G y ∂R := (lintegral_map hG hT).symm
  have hh : h≤C.k := by
    have hH := H
    dsimp [Data.H] at hH
    omega
  have hF : (∫⁻ y,F y ∂R)=B_L := VisitStackAuxiliaryFixedLengthBankIdentity.actual
    C H hh u Λ ζ hs ht hp E hE hI g₁ g₂ θ₀ hθ₀ θ hθ J hJ k hk hkP hLaw
  have hLc : (∫⁻ y,L y ∂R)≤P*B := by
    refine (lintegral_mono hLGeom).trans ?_
    rw [lintegral_const_mul' P _ hP,hF]
    refine mul_le_mul' le_rfl ?_
    exact add_le_add le_self_add (Finset.sum_le_sum (fun _ _=>le_self_add.trans le_self_add))
  have hWc : (∫⁻ y,W y ∂R)≤Q*B_W :=
    VisitStackAuxiliaryFixedLengthOmegaW.at_length C H ht u Λ ζ hs hp E hE.measurable Q hQ W hW hWGeom
  have hB : (∫⁻ y,costs C H t u Λ ζ s p y ∂Z)=B :=
    VisitStackAuxiliaryFixedLengthOriginalErrors.actual C H ht u Λ ζ s hp (fun _=>false)
  have hB' : B=∑j,∫⁻ x,row C H t u Λ ζ j s x p ∂Λ.fst := by
    simp only [row,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
      Bool.false_eq_true,↓reduceIte]
    have hField (w : N C.p h) : (∑j : Fin 3,A₂ w (field j))=A₂ w .lag+A₂ w .vel+A₂ w .residual := by
      rw [Fin.sum_univ_three,show field (0:Fin 3)=.lag from rfl,
        show field (1:Fin 3)=.vel from rfl,show field (2:Fin 3)=.residual from rfl]
    have hl : (∑w,∑j : Fin 3,A₂ w (field j))=∑w,(A₂ w .lag+A₂ w .vel+A₂ w .residual) :=
      Finset.sum_congr rfl (fun w _=>hField w)
    change A₀+A₁+(∑w,(A₂ w .lag+A₂ w .vel+A₂ w .residual))=
      A₁+A₀+(∑w,∑j : Fin 3,A₂ w (field j))
    rw [hl]
    ac_rfl
  let LW := fun z : Space d×(A C)=>L (T z)+W (T z)
  have hLW : Measurable LW := hLm.add hWm
  change (∫⁻ z,LW z+costs C H t u Λ ζ s p z ∂Z)≤_
  rw [lintegral_add_left hLW]
  have hLWe : (∫⁻ z,LW z ∂Z)=(∫⁻ z,L z ∂R)+(∫⁻ z,W z ∂R) := by
    unfold LW
    rw [lintegral_add_left hLm,hOm L hL,hOm W hW]
  rw [hLWe,hB,←hB']
  exact (add_le_add (add_le_add hLc hWc) le_rfl).trans_eq (by ring)

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega.at_length
