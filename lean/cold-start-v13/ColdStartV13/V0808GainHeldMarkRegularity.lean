import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitHardPolynomialInputs

/-! Spatial Regular fields for the original affine chronological marks.
The multiplier and offset are frozen before precision is changed, so
one compact uniform derivative estimate suffices for the normalized
old score and both actual marks. -/
namespace ColdStartV13.V0808GainHeldMarkRegularity
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitHardPolynomialInputs (Poly C1Poly poly_add c1poly_bilinear)
noncomputable section
variable {S X G : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (X→L[ℝ]G)] [BorelSpace (X→L[ℝ]G)]
  [SecondCountableTopology X] [SecondCountableTopology G]

/-- This lemma covers either projected native mark. It requires no
lower-window integrability or derivative estimate for the result. -/
theorem actual (a v : ℝ) (hav : a+1≤v)
    (A : S→X→L[ℝ]G) (B : S→G)
    (hAC : ContDiff ℝ 2 A) (hBC : ContDiff ℝ 2 B)
    (hAP : C1Poly A) (hBP : C1Poly B)
    (Z : ℝ→S→X) (hZM : Measurable (Function.uncurry Z))
    (hZC : ∀p,ContDiff ℝ 2 (Z p)) (hZP : ∀p,C1Poly (Z p))
    (hZU : ∃ C≥0,∃ n : ℕ,∀p∈Icc a v,∀z,
      ‖Z p z‖≤C*(1+‖z‖)^n ∧ ‖fderiv ℝ (Z p) z‖≤C*(1+‖z‖)^n) :
    let Φ := fun p z=>B z+A z (Z p z)
    Measurable (Function.uncurry Φ) ∧ (∀p,ContDiff ℝ 2 (Φ p)) ∧ (∀p,C1Poly (Φ p)) ∧
      ∃n : ℕ,∃C≥0,∀p∈Icc a (a+1),∀z,‖fderiv ℝ (Φ p) z‖≤C*(1+‖z‖)^n := by
  intro Φ
  let L : (X→L[ℝ]G)→L[ℝ]X→L[ℝ]G := (ContinuousLinearMap.apply ℝ G).flip
  have hΦC (p : ℝ) : ContDiff ℝ 2 (Φ p) := hBC.add (hAC.clm_apply (hZC p))
  have hΦD (p : ℝ) (z : S) :
      fderiv ℝ (Φ p) z = fderiv ℝ B z+
        L.precompR S (A z) (fderiv ℝ (Z p) z)+
        L.precompL S (fderiv ℝ A z) (Z p z) := by
    have h := L.fderiv_of_bilinear (hAP.1.differentiable_one z) ((hZP p).1.differentiable_one z)
    have hD : DifferentiableAt ℝ (fun w=>L (A w) (Z p w)) z :=
      ((L.contDiff.comp hAP.1).clm_apply (hZP p).1).differentiable_one z
    change fderiv ℝ (fun w=>B w+L (A w) (Z p w)) z=_
    calc
      _ = fderiv ℝ B z+fderiv ℝ (fun w=>L (A w) (Z p w)) z :=
        fderiv_add (hBP.1.differentiable_one z) hD
      _ = _ := by rw [h,add_assoc]
  have hEval : Continuous (fun w : (X→L[ℝ]G)×X=>w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ⟨(hBC.continuous.measurable.comp measurable_snd).add
    (hEval.measurable.comp
      ((hAC.continuous.measurable.comp measurable_snd).prodMk hZM)),hΦC,?_,?_⟩
  · intro p
    have h := c1poly_bilinear L hAP (hZP p)
    refine ⟨(hΦC p).of_le (by norm_num),poly_add hBP.2.1 h.2.1,?_⟩
    have he : fderiv ℝ (Φ p) = fun z=>fderiv ℝ B z+
        (L.precompR S (A z) (fderiv ℝ (Z p) z)+L.precompL S (fderiv ℝ A z) (Z p z)) :=
      funext (fun z=>(hΦD p z).trans (add_assoc _ _ _))
    have hp := h.2.2
    have he' : fderiv ℝ (fun z=>L (A z) (Z p z)) = fun z=>
        L.precompR S (A z) (fderiv ℝ (Z p) z)+L.precompL S (fderiv ℝ A z) (Z p z) :=
      funext (fun z=>L.fderiv_of_bilinear (hAP.1.differentiable_one z) ((hZP p).1.differentiable_one z))
    rw [he'] at hp
    rw [he]
    exact poly_add hBP.2.2 hp
  · obtain ⟨C₁,hC₁,n₁,h₁⟩ := hAP.2.1
    obtain ⟨C₂,hC₂,n₂,h₂⟩ := hAP.2.2
    obtain ⟨C₀,hC₀,n₀,h₀⟩ := hBP.2.2
    obtain ⟨C,hC,n,hZ⟩ := hZU
    let N := n₀+(n₁+n)+(n₂+n)
    let D := C₀+‖L‖*C₁*C+‖L‖*C₂*C
    refine ⟨N,D,by dsimp [D]; positivity,?_⟩
    intro p hp z
    let t := 1+‖z‖
    have hT : 1≤t := by dsimp [t]; linarith [norm_nonneg z]
    obtain ⟨hZ₀,hZ₁⟩ := hZ p ⟨hp.1,hp.2.trans hav⟩ z
    have hRbound : ‖L.precompR S (A z) (fderiv ℝ (Z p) z)‖≤
        ‖L‖*‖A z‖*‖fderiv ℝ (Z p) z‖ := by
      change ‖(L (A z)).comp (fderiv ℝ (Z p) z)‖≤_
      exact (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _))
    have hLbound : ‖L.precompL S (fderiv ℝ A z) (Z p z)‖≤
        ‖L‖*‖fderiv ℝ A z‖*‖Z p z‖ := by
      change ‖(L.flip (Z p z)).comp (fderiv ℝ A z)‖≤_
      calc
        _ ≤ ‖L.flip‖*‖Z p z‖*‖fderiv ℝ A z‖ := (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (L.flip.le_opNorm _) (norm_nonneg _))
        _ = _ := by rw [opNorm_flip]; ring
    have est {u w c d : ℝ} {i j : ℕ} (hc : 0≤c) (hw₀ : 0≤w)
        (hu : u≤c*t^i) (hw : w≤d*t^j) :
        ‖L‖*u*w≤‖L‖*c*d*t^(i+j) := by
      calc
        _ ≤ (‖L‖*(c*t^i))*(d*t^j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg L)) hw hw₀
            (mul_nonneg (norm_nonneg L) (mul_nonneg hc (pow_nonneg (zero_le_one.trans hT) _)))
        _ = _ := by rw [pow_add]; ring
    have hn₀ : n₀≤N := by dsimp [N]; omega
    have hn₁ : n₁+n≤N := by dsimp [N]; omega
    have hn₂ : n₂+n≤N := by dsimp [N]; omega
    rw [hΦD]
    calc
      _ ≤ ‖fderiv ℝ B z‖+‖L.precompR S (A z) (fderiv ℝ (Z p) z)‖+
          ‖L.precompL S (fderiv ℝ A z) (Z p z)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C₀*t^N+(‖L‖*C₁*C)*t^N+(‖L‖*C₂*C)*t^N := by
        refine add_le_add (add_le_add ((h₀ z).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hn₀) hC₀)) ?_) ?_
        · exact (hRbound.trans (est hC₁ (norm_nonneg _) (h₁ z) hZ₁)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hn₁) (by positivity))
        · exact (hLbound.trans (est hC₂ (norm_nonneg _) (h₂ z) hZ₀)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hn₂) (by positivity))
      _ = D*t^N := by dsimp [D]; ring

end
end ColdStartV13.V0808GainHeldMarkRegularity
#assert_standard_axioms ColdStartV13.V0808GainHeldMarkRegularity.actual
