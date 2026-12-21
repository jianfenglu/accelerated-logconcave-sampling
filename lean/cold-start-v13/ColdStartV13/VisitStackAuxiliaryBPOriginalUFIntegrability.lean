import ColdStartV13.VisitTerminalRoughRowBank
import ColdStartV13.VisitTerminalRoughLagCard

namespace ColdStartV13.VisitStackAuxiliaryBPOriginalUFIntegrability
open MeasureTheory
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalRoughRowBank
open scoped ENNReal
noncomputable section
universe u v w
variable {d : ℕ} {Ω : Type u} {B : Type v} {R L : Type w} [MeasurableSpace Ω]
  [NormedAddCommGroup R] [NormedAddCommGroup L]
local notation "X" => Space d

/-- No moment assumption on the new observed scores. Their L²
integrability follows from the old source Fisher and the actual
heterogeneous root/local row charges on the very same observation,
before applying the two conditional score identities. -/
theorem actual (D : Data d) (μ : Measure Ω) (O : Ω→B)
    (u δ he U F : B→X)
    (root : B→R) (localRow : B→N D.p (D.H-1)→L) (s K : ℝ) (hK : 0≤K)
    (iu : MemLp (u ∘ O) 2 μ)
    (md : AEStronglyMeasurable (δ ∘ O) μ)
    (mh : AEStronglyMeasurable (he ∘ O) μ)
    (mr : AEStronglyMeasurable (root ∘ O) μ)
    (ml : ∀i,AEStronglyMeasurable (fun x=>localRow (O x) i) μ)
    (br : (∫⁻ x,ENNReal.ofReal (‖root (O x)‖^2) ∂μ)≤ENNReal.ofReal (2+4*(D.q⁻¹)^110*K))
    (bl : ∀i,(∫⁻ x,ENNReal.ofReal (‖localRow (O x) i‖^2) ∂μ)≤ENNReal.ofReal (2+4*(D.q⁻¹)^110*K))
    (hu : ∀x,U x=u x+δ x) (hF : ∀x,F x=he x-s • (u x+δ x))
    (hg : ∀ᵐ x ∂μ,‖δ (O x)‖^2+‖he (O x)‖^2≤
      (D.q⁻¹)^23*(‖root (O x)‖^2+∑i,‖localRow (O x) i‖^2)) :
    MemLp (U ∘ O) 2 μ ∧ MemLp (F ∘ O) 2 μ := by
  let Ix := Option (N D.p (D.H-1))
  let M : B → (i : Ix) → Fiber R L i :=
    ofViews (N:=N D.p (D.H-1)) (R:=R) (L:=L) (Q:=B) root localRow
  have mM (i : Ix) : AEStronglyMeasurable (fun x=>M (O x) i) μ :=
    measurable_rows (N:=N D.p (D.H-1)) (R:=R) (L:=L) (P:=Ω) (Q:=B)
      μ O root localRow mr ml i
  have bM (i : Ix) : (∫⁻ x,ENNReal.ofReal (‖M (O x) i‖^2) ∂μ)
      ≤ENNReal.ofReal (2+4*(D.q⁻¹)^110*K) :=
    paid_rows (N:=N D.p (D.H-1)) (R:=R) (L:=L) (P:=Ω) (Q:=B)
      μ O root localRow _ br bl i
  let A : Ω→Ix→ℝ := fun x i=>‖M (O x) i‖
  have H (x : Ω) (i : Ix) : ‖A x i‖^2=‖M (O x) i‖^2 := by
    dsimp only [A]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hA (i : Ix) : AEStronglyMeasurable (fun x=>A x i) μ := (mM i).norm
  have bA (i : Ix) : (∫⁻ x,ENNReal.ofReal (‖A x i‖^2) ∂μ)
      ≤ENNReal.ofReal (2+4*(D.q⁻¹)^110*K) := by
    simpa only [H] using bM i
  have gA : ∀ᵐ x ∂μ,‖δ (O x)‖^2+‖he (O x)‖^2≤(D.q⁻¹)^23*∑i,‖A x i‖^2 := by
    filter_upwards [hg] with x hx
    have hSum : (∑ i : Ix,‖A x i‖^2)=
        ‖root (O x)‖^2+∑ i : N D.p (D.H-1),‖localRow (O x) i‖^2 := by
      calc
        _ = ∑ i : Ix,‖M (O x) i‖^2 :=
          Finset.sum_congr rfl (fun i _=>H x i)
        _ = _ := by
          change (∑ i : Option (N D.p (D.H-1)),
            ‖ofViews (N:=N D.p (D.H-1)) (R:=R) (L:=L) (Q:=B) root localRow (O x) i‖^2)=_
          exact square_sum (N:=N D.p (D.H-1)) (R:=R) (L:=L) (Q:=B) root localRow (O x)
    rw [hSum]
    exact hx
  have hb := VisitTerminalRoughLagPolynomial.qInv_ge_two D
  have hn : (Fintype.card Ix:ℝ)≤(D.q⁻¹)^2 := (VisitTerminalRoughLagCard.actual D).2.1
  obtain ⟨idlt,ihe,_⟩ := VisitTerminalRoughLagAggregate.same_law (j:=23) μ (δ ∘ O) (he ∘ O) A
    hb (le_refl (0:ℝ)) hK hn md mh hA gA bA
  have iU := iu.add idlt
  have iF := ihe.sub (iU.const_smul s)
  have eU : U ∘ O=(u ∘ O)+(δ ∘ O) := funext fun x=>hu (O x)
  have eF : F ∘ O=(he ∘ O)-s • ((u ∘ O)+(δ ∘ O)) := funext fun x=>hF (O x)
  exact ⟨eU.symm ▸ iU,eF.symm ▸ iF⟩

end
end ColdStartV13.VisitStackAuxiliaryBPOriginalUFIntegrability
#print axioms ColdStartV13.VisitStackAuxiliaryBPOriginalUFIntegrability.actual
