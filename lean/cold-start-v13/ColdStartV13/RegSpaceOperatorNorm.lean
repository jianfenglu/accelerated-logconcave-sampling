import ColdStartV13.RegSpaceForceCaps
import ColdStartV13.ImplicitRowLinearSplit

/-!
# Dimension-free ordinary force jet operator norm from the actual split
-/

namespace ColdStartV13.RegSpaceOperatorNorm

open Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStars
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceForceCaps
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose
  ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem energy_euclidean_norm_sq (v : V ι) : energy (fun i=>v i)=‖v‖^2 := by
  rw [← sqrt_energy_eq_norm,Real.sq_sqrt (energy_nonneg _)]

private def coordWord {n : ℕ} (v : Fin n→V ι) (w : Fin n→ι) : ℝ :=
  ∏ j,v j (w j)

omit [DecidableEq ι] in
private theorem coordWord_energy {n : ℕ} (v : Fin n→V ι) :
    energy (coordWord v)=(∏ j,‖v j‖)^2 := by
  unfold energy coordWord
  simp_rw [← Finset.prod_pow]
  calc
    _ = ∏ j, ∑ i : ι, (v j i)^2 :=
      (Fintype.prod_sum (κ:=fun _ : Fin n=>ι) fun j i=>(v j i)^2).symm
    _ = _ := prod_congr rfl (fun j _=>energy_euclidean_norm_sq (v j))

/-- The true multilinear Fréchet coefficient norm is controlled by
any supplied all-split bound. The proof tests the output-vs-input
split against the rank-one tensor product of the actual input
vectors; its Euclidean energy is exactly the product of energies. -/
theorem multilinear_norm_le_split {n : ℕ} (hn : 0<n) (C : V ι [×n]→L[ℝ] V ι)
    {c : ℝ} (hc : 0≤c) (h : allSplits (coeffTensor C) c) : ‖C‖≤c := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let M := fun (k : ι) (z : Fin n→ι) => C (fun j=>basisDir (z j)) k
  have hMat : splitBound M c := by
    have h' := allSplits_rename (Equiv.sumComm PUnit.{1} (Fin n)) h
    have hE := edgeOp_bound h'
    have hE' : splitBound (fun z k=>M k z) c :=
      (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq _ inferInstance _ inferInstance _ _).mp hE
    exact ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose hE'
  apply ContinuousMultilinearMap.opNorm_le_bound hc
  intro v
  have hExp : C v = ∑ z : Fin n→ι, coordWord v z • C (fun j=>basisDir (z j)) := by
    calc
      C v = C (fun j => ∑ k,v j k • basisDir k) := by
        simp_rw [ColdStartV13.ImplicitRowStarCML.basisDir_sum]
      _ = ∑ z : Fin n→ι, C (fun j=>v j (z j) • basisDir (z j)) :=
        C.map_sum (fun j k=>v j k • basisDir k)
      _ = _ := by simp_rw [ContinuousMultilinearMap.map_smul_univ,coordWord]
  have hAct : action M (coordWord v) = fun k=>C v k := by
    funext k
    have he := congrArg (PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) k) hExp
    simpa only [action,M,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul,mul_comm] using he.symm
  have hNorm := energyBound_of_splitBound hc hMat (coordWord v)
  rw [hAct,coordWord_energy,energy_euclidean_norm_sq] at hNorm
  have hN := Real.sqrt_le_sqrt hNorm
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc,
    Real.sqrt_sq (prod_nonneg fun _ _=>norm_nonneg _)] at hN

/-- Exact ordinary normalized force jet cap from the genuine
positive-width posterior tensor. It is independent of dimension. -/
theorem posteriorForce_jet_norm (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0<r) (y : V ι) {n : ℕ} (hn : 0<n) :
    ‖jet (posteriorForce F r) y n‖≤(a:ℝ)*(2:ℝ)^n*r/r^n :=
  multilinear_norm_le_split hn _ (by positivity) (posteriorForce_allSplits F ha hF hcv hL hZ hr y n)

/-- Ordinary unnormalized force derivative bound, in the true
Banach multilinear operator norm. -/
theorem posteriorForce_iteratedFDeriv_norm (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0<r) (y : V ι) {n : ℕ} (hn : 0<n) :
    ‖iteratedFDeriv ℝ n (posteriorForce F r) y‖≤(a:ℝ)*(2:ℝ)^n*(n.factorial:ℝ)*r/r^n := by
  have hh := posteriorForce_jet_norm F ha hF hcv hL hZ hr y hn
  have hfac : 0<(n.factorial:ℝ) := by positivity
  rw [jet,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hfac.le)] at hh
  have h := mul_le_mul_of_nonneg_left hh hfac.le
  rwa [← mul_assoc,mul_inv_cancel₀ hfac.ne',one_mul,
    show (n.factorial:ℝ)*((a:ℝ)*(2:ℝ)^n*r/r^n)=(a:ℝ)*(2:ℝ)^n*(n.factorial:ℝ)*r/r^n by ring] at h

end
end ColdStartV13.RegSpaceOperatorNorm
