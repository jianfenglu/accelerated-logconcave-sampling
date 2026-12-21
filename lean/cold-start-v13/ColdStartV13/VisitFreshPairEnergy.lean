import ColdStartV13.VisitFreshJointScore
namespace ColdStartV13.VisitFreshPairEnergy
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.VisitFreshPullback ColdStartV13.VisitFreshJointScore
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open private gaussianPDF'_pos forceWeight_pos from ColdStartV13.VisitFreshPullback
open private smoothed_eq log_prior det_C2 from ColdStartV13.VisitFreshJointScore
open private pos_normalizer from ColdStartV13.GaussianObservation
open scoped ContDiff BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "A" => (E×E)
local notation "P" => (E×(E×E))
omit [FiniteDimensional ℝ E] in
theorem pair_chartLog_energy (μ : Measure E) [IsProbabilityMeasure μ] (x : E) {r : ℝ}
    (g₁ g₂ : ℝ) (hr : 0<r) (hs : 0<noiseScale g₁ g₂) (θ : A≃ᵐA) (D : A→A→L[ℝ]A)
    (hD : ∀ u,0<(D u).det) (z : A) :
    chartLog gaussianPairPDF (fun y => gaussianPairPDF y*pairForceWeight μ x r g₁ g₂ y) θ D z =
      (1/2:ℝ)*(‖(θ z).1‖^2+‖(θ z).2‖^2-‖z.1‖^2-‖z.2‖^2) +
      smoothedPotential μ (r*noiseScale g₁ g₂) (x+r • (g₁ • (θ z).1+g₂ • (θ z).2)) -
      smoothedPotential μ r x-log (D z).det := by
  let s := noiseScale g₁ g₂
  have hpos (u : A) : 0<gaussianPairPDF u := mul_pos (gaussianPDF'_pos _) (gaussianPDF'_pos _)
  have hw : 0<pairForceWeight μ x r g₁ g₂ (θ z) := forceWeight_pos μ x hr hs _ _
  have hc (t : ℝ) (ht : 0<t) (y : E) : 0<prefactor E t*normalizer μ t y :=
    mul_pos (by unfold prefactor;positivity) (pos_normalizer μ t y)
  unfold chartLog
  rw [log_div (hpos z).ne' (mul_ne_zero (mul_ne_zero (hpos _).ne' hw.ne') (hD z).ne'),
    log_mul (mul_ne_zero (hpos _).ne' hw.ne') (hD z).ne',log_mul (hpos _).ne' hw.ne']
  simp only [gaussianPairPDF,log_mul (gaussianPDF'_pos _).ne' (gaussianPDF'_pos _).ne',log_prior,
    pairForceWeight,forceWeight,backProjection_center,
    log_div (hc _ (mul_pos hr hs) _).ne' (hc _ hr _).ne',smoothed_eq]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace constant for the *product max norm*, not an assumed Hilbert
structure on E×E. Off-diagonal blocks do not contribute. -/
theorem trace_pair (T : A→L[ℝ]A) : |LinearMap.trace ℝ A T.toLinearMap| ≤
    (2*Module.finrank ℝ E)*‖T‖ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let B := b.toBasis.prod b.toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ B,Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _ : Fin (Module.finrank ℝ E)⊕Fin (Module.finrank ℝ E), ‖T‖ := by
        apply Finset.sum_le_sum
        intro i _
        have hcoord (i : Fin (Module.finrank ℝ E)) (v : E) : |b.toBasis.repr v i| ≤ ‖v‖ := by
          simpa only [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
            b.orthonormal.norm_eq_one,one_mul] using abs_real_inner_le_norm (b i) v
        simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,←Module.Basis.coord_apply]
        cases i with
        | inl i =>
          simp only [B] at *
          change |b.toBasis.repr (T (B (.inl i))).1 i| ≤ _
          refine (hcoord i _).trans ((norm_fst_le _).trans ((T.le_opNorm _).trans ?_))
          have hv : ‖B (.inl i)‖=1 := by simp [B,Prod.norm_def,b.orthonormal.norm_eq_one]
          rw [hv,mul_one]
        | inr i =>
          simp only [B] at *
          change |b.toBasis.repr (T (B (.inr i))).2 i| ≤ _
          refine (hcoord i _).trans ((norm_snd_le _).trans ((T.le_opNorm _).trans ?_))
          have hv : ‖B (.inr i)‖=1 := by simp [B,Prod.norm_def,b.orthonormal.norm_eq_one]
          rw [hv,mul_one]
       _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add];ring

private theorem det_C2_general {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] : ContDiff ℝ 2 (fun T : S→L[ℝ] S => T.det) := by
  classical
  let b := Module.finBasis ℝ S
  have hd (T : S→L[ℝ] S) : T.det = (LinearMap.toMatrix b b T.toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [hd, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  let f := fun i (T : S→L[ℝ] S) => LinearMap.toMatrix b b T.toLinearMap (σ i) i
  have hf (i : Fin (Module.finrank ℝ S)) : ContDiff ℝ 2 (f i) := by
    let L := (b.coord (σ i)).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ S (b i))
    have he : (L : (S→L[ℝ] S)→ℝ) = f i := by
      funext T
      simp only [f,L,LinearMap.toMatrix_apply,← Module.Basis.coord_apply,ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
      rfl
    exact he ▸ L.contDiff
  have h (s : Finset (Fin (Module.finrank ℝ S))) : ContDiff ℝ 2 (fun T => ∏ i ∈ s, f i T) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const : ContDiff ℝ 2 (fun _ : (S→L[ℝ]S) => (1:ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf i).mul ih
  exact h Finset.univ

theorem pair_joint_log_C2 (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ}
    (g₁ g₂ : ℝ) (hr : 0<r) (hs : 0<noiseScale g₁ g₂)
    (θ : E→A≃ᵐA) (D : P→A→L[ℝ]A) (hD : ∀ p,0<(D p).det)
    (hθ : ContDiff ℝ 2 (fun p : P => θ p.1 p.2)) (hd : ContDiff ℝ 2 D) :
    ContDiff ℝ 2 (fun p : P => chartLog gaussianPairPDF
      (fun y => gaussianPairPDF y*pairForceWeight μ p.1 r g₁ g₂ y) (θ p.1) (fun a=>D (p.1,a)) p.2) := by
  simp_rw [pair_chartLog_energy μ _ g₁ g₂ hr hs _ _ (fun a=>hD (_ ,a))]
  let ψ := fun p : P => θ p.1 p.2
  have hc : ContDiff ℝ 2 (fun p : P => p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2)) :=
    contDiff_fst.add (((hθ.fst.const_smul g₁).add (hθ.snd.const_smul g₂)).const_smul r)
  have hdet : ContDiff ℝ 2 (fun p : P=>(D p).det) := by
    exact (det_C2_general (S:=A)).comp hd
  have hl : ContDiff ℝ 2 (fun p : P=>log (D p).det) := hdet.log (fun p=>(hD p).ne')
  have h₁ := hθ.fst.norm_sq (𝕜:=ℝ)
  have h₂ := hθ.snd.norm_sq (𝕜:=ℝ)
  have h₃ := ((contDiff_snd : ContDiff ℝ 2 (Prod.snd : P→A)).fst).norm_sq (𝕜:=ℝ)
  have h₄ := ((contDiff_snd : ContDiff ℝ 2 (Prod.snd : P→A)).snd).norm_sq (𝕜:=ℝ)
  have hk : ContDiff ℝ 2 (fun p : P => (1/2:ℝ)*(‖(ψ p).1‖^2+‖(ψ p).2‖^2-‖p.2.1‖^2-‖p.2.2‖^2)) :=
    contDiff_const.mul (((h₁.add h₂).sub h₃).sub h₄)
  have htotal := hk.add ((smoothedPotential_contDiff μ (mul_pos hr hs)).comp hc)
  exact (htotal.sub ((smoothedPotential_contDiff μ hr).comp contDiff_fst)).sub hl
#print axioms pair_chartLog_energy
#print axioms trace_pair
#print axioms pair_joint_log_C2
end
end ColdStartV13.VisitFreshPairEnergy