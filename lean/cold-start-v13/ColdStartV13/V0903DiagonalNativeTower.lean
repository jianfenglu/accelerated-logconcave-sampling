import ColdStartV13.V0903DiagonalFactor
import ColdStartV13.V0903UpperSameMark
import ColdStartV13.VisitTerminalActualPrecisionPrice
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903DiagonalNativeTower
open Set MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open VisitTerminalPaddedFrame VisitTerminalFreeAxes VisitTerminalNativeRows
open VisitTerminalSpareNativeLaw VisitTerminalSpareRotation
open VisitTerminalNoisyRow (obs)
open VisitTerminalRankLift (gain)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalBetaRowNormal (betaPath exact_endpoint)
open scoped MeasureTheory
noncomputable section
variable {A S E V : Type*} [MeasurableSpace A]
  [NormedAddCommGroup S] [sNS : NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
variable {m : ℕ}
local notation "γ" => stdGaussian E

omit sNS in
/-- The original lower h=1/p read factors pointwise through just the finite
upper two-slot observation (not a larger bank and not p+2). Its old-signal
projection is therefore the projection of the native physical spare score. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (Y : A→S) (T : A→Fin m→E)
    (X : A→E) (mY : Measurable Y) (mT : Measurable T) (mX : Measurable X)
    (F : A→V) (mF : Measurable F) (iF : Integrable F μ) (W : (S×(Fin m→E))×E→V) (mW : StronglyMeasurable W)
    (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    let δ := (rho η)⁻¹
    let B := μ.prod γ
    let P := B.prod γ
    let raw := fun z : (A×E)×E=>F z.1.1
    let H := hi Y T X η p
    let Q := fun z : (A×E)×E=>((Y z.1.1,T z.1.1),upperSpare p δ (X z.1.1) z.1.2 z.2,upperLast p δ (X z.1.1) z.1.2 z.2)
    let L := lo Y T X η i (1/p) p
    let mQ := MeasurableSpace.comap Q inferInstance
    let mL := MeasurableSpace.comap L inferInstance
    let Z := fun z=>W ((Q z).1,(join (u p δ/r p δ) (v p δ/r p δ) (Q z).2).1)
    B[(F ∘ Prod.fst)|MeasurableSpace.comap H inferInstance]=ᵐ[B] W ∘ H →
      mL≤mQ ∧ P[raw|mQ]=ᵐ[P] Z ∧ P[raw|mL]=ᵐ[P] P[Z|mL] := by
  intro δ B P raw H Q L mQ mL Z hW
  let : MeasurableSpace ((A×E)×E) := Prod.instMeasurableSpace
  let l := ldir η
  let e := act η
  let n := ncol η i
  let b := gain p
  let G := fun z : (A×E)×E=>z.2
  let D := fun z : (A×E)×E=>rows (T z.1.1)
  let R := fun z : (A×E)×E=>inflate (D z) (sp m) (gs m) (X z.1.1) z.1.2
  let A₀ := fun z : (A×E)×E=>(Y z.1.1,VisitTerminalNoisyRow.lift (R z) l p (δ^2) (G z))
  obtain ⟨he,hl,hle,hln,hen,hn,hχ,hχ'⟩ := dirs η i hm
  have dlt : δ^2<p := by change (rho η)⁻¹^2<p; linarith
  have ds : inner ℝ (sp m) (sp m)=1 := by simp only [sp,axes,ite_true]
  have da : inner ℝ (gs m) (gs m)=1 := by simp only [gs,axes,ite_true]
  have dsa : inner ℝ (sp m) (gs m)=0 := by simp [sp,gs,axes]
  let inflateQ := fun v : (S×(Fin m→E))×(E×E)=>(v.1.1,inflate (rows v.1.2) (sp m) (gs m) v.2.1 v.2.2)
  have mI : Measurable inflateQ := by
    have hR : Measurable (fun v : (S×(Fin m→E))×(E×E)=>rows v.1.2) :=
      (measurable_rows (E:=E) (m:=m)).comp (measurable_snd.comp measurable_fst)
    have hS (a : C m) : Measurable (fun q : E=>(innerSL ℝ a).smulRight q) :=
      (ContinuousLinearMap.smulRightL ℝ (C m) E (innerSL ℝ a)).continuous.measurable
    exact (measurable_fst.comp measurable_fst).prodMk ((hR.add ((hS _).comp (measurable_fst.comp measurable_snd))).add
      ((hS _).comp (measurable_snd.comp measurable_snd)))
  have eqI : A₀=inflateQ ∘ Q := by
    funext z
    exact Prod.ext rfl (coefficients (D z) (sp m) (gs m) (X z.1.1) z.1.2 z.2 p δ ds da dsa
      (free (T z.1.1)).1 (free (T z.1.1)).2)
  have hisub : MeasurableSpace.comap A₀ (borel (S×(C m→L[ℝ]E)))≤mQ := by
    rw [eqI,←MeasurableSpace.comap_comp,←BorelSpace.measurable_eq]
    exact MeasurableSpace.comap_mono mI.comap_le
  have hdiag := (exact_endpoint l e n hl he hle hln hen hn hχ hχ' hp).2
  let a := betaPath e (e-l) b
  have eqL : L=fun z=>((Y z.1.1,R z n),R z a.1+a.2 • G z) := by
    funext z
    change ((Y z.1.1,R z n),obs (R z) l e (1/p) p (δ^2) (G z)) = _
    rw [show a=VisitTerminalReadGeometry.path l e (δ^2) p (1/p) from hdiag]
    dsimp only [VisitTerminalReadGeometry.path,VisitTerminalFixedHClock.noiseSD,obs]
    rw [ContinuousLinearMap.map_smul,smul_add,smul_smul]
  have hsub : mL≤mQ := by
    change MeasurableSpace.comap L inferInstance≤mQ
    rw [eqL]
    exact (V0903DiagonalFactor.comap η i hm hp (fun z : (A×E)×E=>Y z.1.1) R G).trans hisub
  have amp := VisitTerminalPaddedSpareBound.amplitude η i hm hp
  have hH : (fun z : A×E=>((Y z.1,T z.1),spareRead p δ (X z.1) z.2))=H := by
    funext z
    exact Prod.ext rfl (by dsimp only [spareRead]; rw [amp.1,amp.2]; rfl)
  have hiW := V0903UpperSameMark.actual μ (fun z=>(Y z,T z)) X F (mY.prodMk mT) mX mF iF W mW dlt
  dsimp only at hiW
  rw [hH] at hiW
  have hZ : P[raw|mQ]=ᵐ[P] Z := hiW hW
  have mQt : Measurable Q := by
    have my : Measurable (fun z : (A×E)×E=>Y z.1.1) := mY.comp (measurable_fst.comp measurable_fst)
    have mt : Measurable (fun z : (A×E)×E=>T z.1.1) := mT.comp (measurable_fst.comp measurable_fst)
    have mx : Measurable (fun z : (A×E)×E=>X z.1.1) := mX.comp (measurable_fst.comp measurable_fst)
    dsimp [Q,upperSpare,upperLast]
    fun_prop
  have tower : P[P[raw|mQ]|mL]=ᵐ[P] P[raw|mL] :=
    condExp_condExp_of_le (μ:=P) (f:=raw) hsub mQt.comap_le
  exact ⟨hsub,hZ,tower.symm.trans (condExp_congr_ae hZ)⟩

end
end ColdStartV13.V0903DiagonalNativeTower
#assert_standard_axioms ColdStartV13.V0903DiagonalNativeTower.actual
