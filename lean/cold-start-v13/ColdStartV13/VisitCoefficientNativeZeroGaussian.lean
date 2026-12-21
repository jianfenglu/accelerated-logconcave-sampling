import ColdStartV13.VisitCoefficientActualEightPortWiring
import ColdStartV13.VisitCoefficientResidualDyadic
import ColdStartV13.VisitGaussianNativeCubePrice
namespace ColdStartV13.VisitCoefficientNativeZeroGaussian
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientNativeValueRows
open ColdStartV13.VisitCoefficientActualEightPortWiring
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitGaussianInitialMismatch
open scoped ENNReal
noncomputable section

theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
      (u:C.ClockChoice) (i:Root C.p) (b:Prefix C.p C.H) (term:Bool) (x:V (Fin d)),
      (∫⁻ w,∫⁻ g,ENNReal.ofReal (∑j,(gaussianE C u i b term .lag x w g j)^2) ∂stdGaussian (V (Fin d)) ∂stdGaussian (V (Fin d)))≤
        ENNReal.ofReal ((base C)⁻¹^target) ∧
      VisitCoefficientLocalVelocityPrice.fibre C u i b term x≤ENNReal.ofReal ((base C)⁻¹^target) ∧
      VisitCoefficientLocalZeroResidual.fibre C u i b term x≤ENNReal.ofReal ((base C)⁻¹^target):=by
  obtain ⟨B₀,HB⟩:=VisitCoefficientActualEightPortWiring.all target
  let B:=max B₀ (target+5)
  refine ⟨max 8040 (2*(2*(B+8)+3)+1),?_⟩
  intro d C hA u i b term x
  let r:=radius C.q i.val (List.ofFn b.2)
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)
  let ε:=(base C)⁻¹
  have hBig:2≤base C:=(list_budget C i b).1
  have hε₀:0≤ε:=inv_nonneg.mpr ((by norm_num: (0:ℝ)≤2).trans hBig)
  have hε₁:ε≤1:=inv_le_one_of_one_le₀ ((by norm_num: (1:ℝ)≤2).trans hBig)
  have hA₀:8040≤C.A:=(le_max_left _ _).trans hA
  have hAB:2*(2*(B+8)+3)+1≤C.A:=(le_max_right _ _).trans hA
  have hDim:(d:ℝ)≤(2:ℝ)^C.L:=(list_budget C i b).2.1
  obtain ⟨A,φ,Ψ,G⟩:=VisitCoefficientActualEightPortWiring.physical C hr.1 hr.2
  have Hx(y:V (Fin d)):CubeBound C r A (Ψ y) y (ε^(B+8)):=
    VisitGaussianNativeCubePrice.actual C B hA₀ hAB hDim hr.1 hr.2 A φ Ψ G.1 G.2.1 y
  have P:∀x,CubeBound C r A (Ψ x) x (ε^B₀):=by
    intro x
    obtain ⟨v,s,u'⟩:=Hx x
    have he:ε^(B+8)≤ε^B₀:=pow_le_pow_of_le_one hε₀ hε₁ (by have:=le_max_left B₀ (target+5);omega)
    exact ⟨fun t ht k hk j hj=>⟨(v t ht k hk j hj).1,(v t ht k hk j hj).2.trans he⟩,
      fun t ht k hk=>⟨(s t ht k hk).1,(s t ht k hk).2.trans he⟩,
      fun t ht k hk=>⟨(u' t ht k hk).1,(u' t ht k hk).2.trans he⟩⟩
  have hh:=HB C u i b term A φ Ψ G P x
  refine ⟨hh.1,hh.2,?_⟩

  have hE:ε^(B+8)≤ε^(target+5+8):=pow_le_pow_of_le_one hε₀ hε₁ (by have:=le_max_right B₀ (target+5);omega)
  apply VisitCoefficientResidualDyadic.from_real_defects target C u i b term x A φ Ψ G
  · intro t ht v hv c hc
    have h:=(Hx x).1 t ht v hv c hc
    exact ⟨h.1,h.2.trans hE⟩
  · intro t ht v hv
    have h:=(Hx x).2.1 t ht v hv
    exact ⟨h.1,h.2.trans hE⟩

end
end ColdStartV13.VisitCoefficientNativeZeroGaussian
#print axioms ColdStartV13.VisitCoefficientNativeZeroGaussian.actual
