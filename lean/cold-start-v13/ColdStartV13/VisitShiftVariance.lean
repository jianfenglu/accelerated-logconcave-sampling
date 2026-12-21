import ColdStartV13.VisitArrayConditioning
import ColdStartV13.VisitStorageBridge

/-! The variance completion in (shift) and the auxiliary recursion
are exact standardized Gaussian projections of their independent
input arrays. The result exposes those array-law premises explicitly;
the recursive subtree coupling must still supply them. -/
namespace ColdStartV13.VisitShiftVariance

open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitController ColdStartV13.VisitScales
open ColdStartV13.VisitShift
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

def blendWeights {m : ℕ} (b : Fin m → ℝ) (σ endpoint : ℝ) : Fin (m+1) → ℝ :=
  Fin.cons (√(endpoint^2-σ*(∑ i,b i^2))/endpoint) (fun i => √σ*b i/endpoint)

theorem blendWeights_unit {m : ℕ} (b : Fin m → ℝ) {σ ω : ℝ}
    (hσ : 0≤σ) (hω : ω≠0) (hrem : 0≤ω^2-σ*(∑ i,b i^2)) :
    ∑ i, blendWeights b σ ω i ^ 2 = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [blendWeights,Fin.cons_zero,Fin.cons_succ,div_pow,mul_pow,Real.sq_sqrt hσ,Real.sq_sqrt hrem]
  rw [← Finset.sum_div,← Finset.mul_sum,← add_div]
  field_simp
  ring

theorem compensated_shift_standard {m d : ℕ} (b : Fin m → ℝ) {σ ω : ℝ}
    (hσ : 0≤σ) (hω : ω≠0) (hrem : 0≤ω^2-σ*(∑ i,b i^2)) :
    (stdGaussian (ArraySpace (m+1) d)).map (lift (blendWeights b σ ω)).adjoint =
      stdGaussian (Space d) :=
  projection_stdGaussian _ (lift_isometry _ (blendWeights_unit b hσ hω hrem))

def normalizedReference {p d : ℕ} (cfg : Config p d) (j : Fin cfg.row.refs.length) : ℝ :=
  let aw := cfg.row.refs[j]
  (match cfg.scope.getRow aw.1 with
  | some t => aw.2/t.speed
  | none => 0)/cfg.row.radius

theorem ref_mass_sq {p d : ℕ} (cfg : Config p d) :
    ∑ i, (normalizedReference cfg i)^2 = shiftNorm cfg.scope cfg.row ^ 2 := by
  have he (i : Fin cfg.row.refs.length) :
      (normalizedReference cfg i)^2 = entrySq cfg.scope cfg.row.refs[i]/cfg.row.radius^2 := by
    have hAlg (a : Addr p × ℝ) :
        ((match cfg.scope.getRow a.1 with
          | some t => a.2/t.speed
          | none => 0)/cfg.row.radius)^2 = entrySq cfg.scope a/cfg.row.radius^2 := by
      unfold entrySq
      cases cfg.scope.getRow a.1 <;> simp [div_pow]
    exact hAlg cfg.row.refs[i]
  simp_rw [he]
  rw [← Finset.sum_div,shiftNorm_sq_sum,div_pow,Real.sq_sqrt]
  · congr 1
    rw [← List.sum_ofFn]
    congr 1
    exact (List.map_ofFn (f:=fun i : Fin cfg.row.refs.length => cfg.row.refs[i])
      (g:=entrySq cfg.scope)).symm.trans (congrArg (List.map (entrySq cfg.scope)) (List.ofFn_get cfg.row.refs))
  · apply List.sum_nonneg
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    unfold entrySq
    split <;> positivity

def referenceProjection {p d : ℕ} (q : ℝ) (k : ℕ) (cfg : Config p d) :
    ArraySpace (cfg.row.refs.length+1) d →L[ℝ] Space d :=
  (lift (blendWeights (normalizedReference cfg) (ForceTree.noiseVariance (outputWeight p) k)
    (endpoint (R q (cfg.row.radius*cfg.row.speed))))).adjoint

/-- The precise innovation complement chosen by the stored Visit row
has the source unit Gaussian law given a standard reference array. -/
theorem actual_shift_standard {p d : ℕ} (q : ℝ) (k : ℕ) (cfg : Config p d)
    (hω : endpoint (R q (cfg.row.radius*cfg.row.speed)) ≠ 0)
    (hσ : 0≤ForceTree.noiseVariance (outputWeight p) k)
    (hrem : 0≤(endpoint (R q (cfg.row.radius*cfg.row.speed)))^2 -
      ForceTree.noiseVariance (outputWeight p) k * (shiftNorm cfg.scope cfg.row)^2) :
    (stdGaussian (ArraySpace (cfg.row.refs.length+1) d)).map (referenceProjection q k cfg) =
      stdGaussian (Space d) := by
  apply compensated_shift_standard _ hσ hω
  rwa [ref_mass_sq cfg]

def returnWeights {m : ℕ} (w : Fin m → ℝ) (σ : ℝ) : Fin (m+1) → ℝ :=
  Fin.cons (-(√(1+σ*∑ i,w i^2))⁻¹) (fun i => √σ*w i/√(1+σ*∑ j,w j^2))

theorem returnWeights_unit {m : ℕ} (w : Fin m → ℝ) {σ : ℝ} (hσ : 0≤σ) :
    ∑ i, returnWeights w σ i ^ 2 = 1 := by
  let h : ℝ := 1+σ*∑ i,w i^2
  have hpos : 0<h := by unfold h; positivity
  rw [Fin.sum_univ_succ]
  simp only [returnWeights,Fin.cons_zero,Fin.cons_succ,neg_sq,inv_pow,
    div_pow,mul_pow,Real.sq_sqrt hσ]
  rw [← Finset.sum_div,← Finset.mul_sum,← one_div,← add_div]
  change h / (√h)^2 = 1
  rw [Real.sq_sqrt hpos.le,div_self hpos.ne']

theorem auxiliary_return_standard {m d : ℕ} (w : Fin m → ℝ) {σ : ℝ} (hσ : 0≤σ) :
    (stdGaussian (ArraySpace (m+1) d)).map (lift (returnWeights w σ)).adjoint =
      stdGaussian (Space d) :=
  projection_stdGaussian _ (lift_isometry _ (returnWeights_unit w hσ))


theorem noiseVariance_nonneg {I : Type*} [Fintype I] (w : I → ℝ) (n : ℕ) :
    0 ≤ ForceTree.noiseVariance w n := by
  have hsq : 0≤ForceTree.sqMass w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  induction n with
  | zero => rfl
  | succ n ih => exact add_nonneg zero_le_one (mul_nonneg hsq ih)

theorem live_shift_standard {A K s d n : ℕ} {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hcut : A^2≤K) (hd : n+1<K/2) :
    (stdGaussian (ArraySpace (cfg.row.refs.length+1) d)).map
      (referenceProjection (Precision.q A K) (K/2-(n+2)) cfg) =
        stdGaussian (Space d) := by
  have hrem := (live.shift hA hK hdy hcut hd).2
  have hσ := noiseVariance_nonneg (outputWeight (s*A)) (K/2-(n+2))
  apply actual_shift_standard _ _ _ _ hσ (by linarith [hrem])
  intro hZero
  rw [hZero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_sub] at hrem
  linarith [mul_nonneg hσ (sq_nonneg (shiftNorm cfg.scope cfg.row))]

theorem projection_coord {p d : ℕ} (q : ℝ) (k : ℕ) (cfg : Config p d)
    (z : ArraySpace (cfg.row.refs.length+1) d) (i : Fin d) :
    let σ := ForceTree.noiseVariance (outputWeight p) k
    let ω := endpoint (R q (cfg.row.radius*cfg.row.speed))
    referenceProjection q k cfg z i =
      ((√(ω^2-σ*(shiftNorm cfg.scope cfg.row)^2))*z (0,i) +
        ∑ j : Fin cfg.row.refs.length, √σ * normalizedReference cfg j * z (j.succ,i))/ω := by
  intro σ ω
  rw [referenceProjection,adjoint_apply_coord,Fin.sum_univ_succ]
  simp only [blendWeights,Fin.cons_zero,Fin.cons_succ,ref_mass_sq]
  change (√(ω^2-σ*shiftNorm cfg.scope cfg.row^2)/ω)*z (0,i) +
    (∑ j, (√σ*normalizedReference cfg j/ω)*z (j.succ,i)) = _
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div,← add_div]

theorem source_return_standard {p d : ℕ} (n : ℕ) :
    (stdGaussian (ArraySpace (((2^p)^2+1)+1) d)).map
      (lift (returnWeights (outputWeight p) (ForceTree.noiseVariance (outputWeight p) n))).adjoint =
      stdGaussian (Space d) :=
  auxiliary_return_standard _ (noiseVariance_nonneg _ _)


theorem source_return_projection_coord {p d : ℕ} (n : ℕ)
    (z : ArraySpace (((2^p)^2+1)+1) d) (i : Fin d) :
    let σ := ForceTree.noiseVariance (outputWeight p) n
    let σ' := ForceTree.noiseVariance (outputWeight p) (n+1)
    (lift (returnWeights (outputWeight p) σ)).adjoint z i =
      ((∑ j : VisitGrid.Clock p, √σ*outputWeight p j*z (j.succ,i))-z (0,i))/√σ' := by
  intro σ σ'
  unfold σ' ForceTree.noiseVariance
  change (lift (returnWeights (outputWeight p) σ)).adjoint z i =
    ((∑ j : VisitGrid.Clock p, √σ*outputWeight p j*z (j.succ,i))-z (0,i))/
      √(1+ForceTree.sqMass (outputWeight p)*σ)
  rw [adjoint_apply_coord,Fin.sum_univ_succ]
  have he : σ * ∑ j, outputWeight p j^2 = ForceTree.sqMass (outputWeight p)*σ := by
    rw [ForceTree.sqMass,mul_comm]
  simp only [returnWeights,Fin.cons_zero,Fin.cons_succ,he]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  ring

end
end ColdStartV13.VisitShiftVariance
