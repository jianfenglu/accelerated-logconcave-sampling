import ColdStartV13.VisitGainColumnPhysicalSplit
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitSparePrecisionSpeed
namespace ColdStartV13.VisitNativeSpareReadSplit
open Set Filter MeasureTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareRead ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitGainColumnPhysicalSplit ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitSparePrecisionSpeed
noncomputable section
set_option maxHeartbeats 900000
theorem read_split {d n : ℕ} (η : Fin n→ℝ) (A : ArraySpace (n+1) d) :
    let ρ := Real.sqrt (1-∑ i,(η i)^2)
    (lift (spareCompletion η)).adjoint A =
      (lift (nonspare η)).adjoint A+ρ • readBlock (Fin.last n) A := by
  intro ρ
  ext j
  change ((lift (spareCompletion η)).adjoint A).ofLp j =
    ((lift (nonspare η)).adjoint A).ofLp j + ρ * (readBlock (Fin.last n) A).ofLp j
  rw [adjoint_apply_coord,adjoint_apply_coord]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [spareCompletion,nonspare,Fin.snoc_castSucc,Fin.snoc_last,zero_mul,add_zero]
  rfl
theorem native_gain {n : ℕ} (η : Fin n→ℝ) (hη : ∑ i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    spareGain (spareCompletion η) (Fin.last n) (precisionGain p)=
      Real.sqrt (spareVariance (∑i,(η i)^2) p)/Real.sqrt (1-∑ i,(η i)^2) := by
  rw [VisitReducedArrayGainGeometry.reduced_enlarged_spare_gain_exact η hη]
  have hp0 : 0≤p/(1+p) := by positivity
  unfold precisionGain spareVariance
  rw [Real.sq_sqrt hp0]
theorem native_spare {d n : ℕ} (η : Fin n→ℝ) (hη : ∑ i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (P : Space d) (A : ArraySpace (n+1) d) (G : Space d) :
    let c := ∑ i,(η i)^2
    let Y := replaceProjection (lift (spareCompletion η)) P A
    let R := (lift (nonspare η)).adjoint Y
    let a := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let S := attenuateSample (lift (spareCompletion η)) (lift (basis (Fin.last n))) a (Real.sqrt (1-a^2)) P (A,G)
    (∀ i : Fin n,readBlock i.castSucc S=readBlock i.castSucc Y) ∧
    readBlock (Fin.last n) S=(Real.sqrt (spareVariance c p)/(1-c)) • (P-R)+(Real.sqrt (1-a^2)) • G := by
  intro c Y R a S
  have hρ : 0<Real.sqrt (1-c) := Real.sqrt_pos.mpr (by change 0<1-∑ i,(η i)^2; linarith)
  have hJ : (lift (d:=d) (spareCompletion η)).adjoint.comp (lift (spareCompletion η))=ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ (spareCompletion_unit η (hη.trans (by norm_num)))
  have hR := read_replacement (lift (spareCompletion η)) hJ P A
  have hR' : Real.sqrt (1-c) • readBlock (Fin.last n) Y=P-R := by
    have H := read_split η Y
    dsimp only at H
    rw [show (lift (spareCompletion η)).adjoint Y=P from hR] at H
    rw [H]; dsimp [R,c]; abel
  have hg : a=Real.sqrt (spareVariance c p)/Real.sqrt (1-c) := native_gain η hη hp
  refine ⟨?_,?_⟩
  · intro i
    ext j
    change S (i.castSucc,j)=Y (i.castSucc,j)
    rw [attenuation_changes_only_spare (spareCompletion η) (Fin.last n) a _ P (A,G) (i.castSucc,j)]
    exact ite_eq_right (Fin.castSucc_ne_last i)
  · have he : readBlock (Fin.last n) S = a • readBlock (Fin.last n) Y+(Real.sqrt (1-a^2)) • G := by
      ext j
      change S (Fin.last n,j)=a*Y (Fin.last n,j)+(Real.sqrt (1-a^2))*G j
      rw [attenuation_changes_only_spare (spareCompletion η) (Fin.last n) a _ P (A,G) (Fin.last n,j)]
      simp only [ite_true]
      rfl
    rw [he]
    have hcoeff : a=(Real.sqrt (spareVariance c p)/(1-c))*Real.sqrt (1-c) := by
      rw [hg]
      have hs : Real.sqrt (1-c) * Real.sqrt (1-c)=1-c := by
        rw [←pow_two,Real.sq_sqrt (Real.sqrt_pos.mp hρ).le]
      field_simp [hρ.ne',show 1-c≠0 from (Real.sqrt_pos.mp hρ).ne']
      rw [pow_two,hs]
    rw [show a • readBlock (Fin.last n) Y=
      (Real.sqrt (spareVariance c p)/(1-c)) • (Real.sqrt (1-c) • readBlock (Fin.last n) Y) from by rw [smul_smul,←hcoeff]]
    rw [hR']
end
end ColdStartV13.VisitNativeSpareReadSplit
#print axioms ColdStartV13.VisitNativeSpareReadSplit.native_spare
