import ColdStartV13.VisitAngularZeroSpare
import ColdStartV13.VisitGainSpareScalar
namespace ColdStartV13.VisitGainColumnPhysicalSplit
open Set Filter
open scoped Topology
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareRead
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 700000
def nonspare {n : ℕ} (η : Fin n→ℝ) : Fin (n+1)→ℝ := Fin.snoc η 0
theorem nonspare_col {n : ℕ} (η : Fin n→ℝ) {p : ℝ} (hp : 10≤p) :
    let β := precisionGain p
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    (fun j=>if j=Fin.last n then 0 else β*b j)=nonspare η := by
  intro β b
  have hp' := (precisionGain_bounds hp).1.ne'
  funext j
  induction j using Fin.lastCases with
  | last => simp [nonspare]
  | cast i =>
    have h : i.castSucc≠Fin.last n := Fin.castSucc_ne_last i
    rw [ite_eq_right h]
    change β*((if i.castSucc=Fin.last n then _ else spareCompletion η i.castSucc)/β) = (@Fin.snoc n (fun _ : Fin (n+1)=>ℝ) η 0) i.castSucc
    rw [ite_eq_right h,spareCompletion,Fin.snoc_castSucc,Fin.snoc_castSucc]
    rw [← mul_div_assoc]
    exact (mul_div_cancel_left₀ (η i) (show β≠0 from hp'))
theorem nonspare_derivative {n : ℕ} (c : Fin n→ℝ) (hc : ∑ i,(c i)^2≤1/128)
    (ζ : ℝ→Fin n→ℝ) (t : ℝ) (hz : ∀j,0≤ζ t j ∧ ζ t j≤1)
    (hs : ∀ j,ContDiffAt ℝ 2 (fun s=>ζ s j) t) {p : ℝ} (hp : 10≤p) :
    let η := fun s=>reduced c (ζ s)
    let β := precisionGain p
    let b := fun s=>observedColumn (spareCompletion (η s)) (Fin.last n) β
    (fun j=>if j=Fin.last n then 0 else β*deriv (fun s=>b s j) t) =
      nonspare (fun i=>deriv (fun s=>η s i) t) := by
  intro η β b
  funext j
  induction j using Fin.lastCases with
  | last => simp [nonspare]
  | cast i =>
    have h : i.castSucc≠Fin.last n := Fin.castSucc_ne_last i
    rw [ite_eq_right h]
    simp only [nonspare,Fin.snoc_castSucc]
    have e : (fun s=>β*b s i.castSucc)=(fun s=>η s i) := by
      funext s
      have H := congrFun (nonspare_col (η s) hp) i.castSucc
      simpa only [h,ite_false,nonspare,Fin.snoc_castSucc] using H
    have H := ((VisitNativeGainReadJet.observed_gain_jet c hc ζ t hz hs hp i.castSucc).differentiableAt (by norm_num)).hasDerivAt.const_mul β
    exact ((e ▸ H).deriv).symm
end
end ColdStartV13.VisitGainColumnPhysicalSplit
#print axioms ColdStartV13.VisitGainColumnPhysicalSplit.nonspare_derivative
