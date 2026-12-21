import ColdStartV13.VisitGaussianNativePostfitChild

namespace ColdStartV13.VisitGaussianPostfitLocalStencils
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureError
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientLocalCPrecision
open ColdStartV13.VisitCoefficientNativeValueRows ColdStartV13.VisitCoefficientActualEightPortWiring
open ColdStartV13.VisitCoefficientNativePortPipeline ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitGaussianInitialMismatch (rms)
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- Raw observation and clock stencils, at all real indices of the
actual prescribed cube, on precisely the supplied genuine orbit.
Both kinds of errors are obtained from the same unconditional cube. -/
theorem actual (C:Data d) (i:Root C.p) (l:Prefix C.p C.H) (B:ℕ)
    (hA₀:8040≤C.A) (hAB:2*(2*(B+8)+3)+1≤C.A):
    let r:=radius C.q i.val (List.ofFn l.2)
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn l.2)
    let e:=(base C)⁻¹^B
    ∀ (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z),SmoothGenuine C r A φ Ψ →
    ∀x:E,∀u∈unit,
      (∀v∈unit,∀c∈unit,let W:=werr C r x (Ψ x) A u v c
        MemLp W 2 Γ ∧ rms Γ W≤e) ∧
      (∀c∈unit,let D:=G C r x (Ψ x) A u c
        MemLp D 2 Γ ∧ rms Γ D≤e) ∧
      (∀dot b term:Bool,let D:=Raw C r x (Ψ x) A u dot b term (φ x) (VisitCoefficientZeroSkewOrbit.velocity C x hr.1 hr.2)
        MemLp D 2 Γ ∧ rms Γ D≤e):=by
  intro r hr e A φ Ψ HG x u hu
  let η:=(base C)⁻¹^(B+8)
  let ψ:=(C.q^2)^2/(C.L:ℝ)
  have hD:1≤base C:=by unfold base;exact one_le_pow₀ (by norm_num)
  have hε:0≤(base C)⁻¹:=inv_nonneg.mpr (zero_le_one.trans hD)
  have hη:0≤η:=pow_nonneg hε _
  have hηe:η≤e:=pow_le_pow_of_le_one hε (inv_le_one_of_one_le₀ hD) (by omega)
  obtain ⟨_,hDim,_,_,_,_⟩:=list_budget C i l
  have Hcube:CubeBound C r A (Ψ x) x η:=
    VisitGaussianNativeCubePrice.actual C B hA₀ hAB hDim hr.1 hr.2 A φ Ψ HG.1 HG.2.1 x
  have HV:=VisitCoefficientScheduledValuePrice.price C hr.1 A φ Ψ HG.1 HG.2.1
    HG.2.2.2.1 HG.2.2.1 HG.2.2.2.2 x hη hη Hcube.1 Hcube.2.1
  have HA:=VisitCoefficientAnalyticAbsorption.actual C i l B η η hη hη le_rfl le_rfl
  have hW:(3*r)*(C.L*η)+((1/2:ℝ)/ψ)*(C.L*η)≤e:=by
    simpa only [mul_assoc,VisitCoefficientDerivativeFixture.R] using HA.1
  have hG:(1/2:ℝ)*(2*η)+(2*r*ψ)*η≤e:=by
    calc _=2*((1/2:ℝ)+r*ψ)*η:=by ring
         _≤_:=HA.2.1
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hterm(term:Bool):(if term then (1:ℝ) else 0)∈unit:=by cases term <;> norm_num [unit]
  have HW:∀v∈unit,∀c∈unit,MemLp (werr C r x (Ψ x) A u v c) 2 Γ ∧
      rms Γ (werr C r x (Ψ x) A u v c)≤e:=fun v hv c hc=>
    ⟨(HV u hu v hv c hc).1.1,(HV u hu v hv c hc).1.2.trans hW⟩
  have HVert:∀c∈unit,MemLp (G C r x (Ψ x) A u c) 2 Γ ∧
      rms Γ (G C r x (Ψ x) A u c)≤e:=fun c hc=>
    ⟨(HV u hu 0 h0 c hc).2.1,(HV u hu 0 h0 c hc).2.2.trans hG⟩
  refine ⟨HW,HVert,?_⟩
  intro dot b term D
  dsimp only [D]
  cases dot
  · rw [VisitCoefficientNativeValueRows.value C x (Ψ x) A (φ x) (HG.1.2.2.1 x) HG.1.1]
    cases b
    · exact HW _ (hterm term) (1/2) hmid
    · exact HVert (1/2) hmid
  · have H:=VisitCoefficientScheduledRawDerivative.price C hr.1 hr.2 A φ Ψ HG.1 HG.2.1
        HG.2.2.2.1 HG.2.2.1 HG.2.2.2.2 x hη hη hu
        (fun v hv=>Hcube.1 u hu v hv (1/2) hmid) (Hcube.2.1 u hu) (Hcube.2.2 u hu) b term
    refine ⟨H.1,H.2.trans ?_⟩
    cases b
    · change (if term then 0 else r*C.L*η)+((1/2:ℝ)/ψ)*C.L*η≤e
      have hR:0≤r*C.L*η:=mul_nonneg (mul_nonneg hr.1.le (Nat.cast_nonneg _)) hη
      have hRt:(if term then 0 else r*C.L*η)≤ r*C.L*η:=by
        cases term
        · exact le_rfl
        · exact hR
      calc _≤r*C.L*η+((1/2:ℝ)/ψ)*C.L*η:=add_le_add hRt le_rfl
           _≤e:=by nlinarith only [hW,hR]
    · exact hηe
end
end ColdStartV13.VisitGaussianPostfitLocalStencils

#print axioms ColdStartV13.VisitGaussianPostfitLocalStencils.actual
