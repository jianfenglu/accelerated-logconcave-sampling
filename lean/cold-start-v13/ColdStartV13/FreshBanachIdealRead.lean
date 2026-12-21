import ColdStartV13.FreshBanachPrimitive
import ColdStartV13.FreshCubeResidual
import ColdStartV13.ImplicitRowsL2


/-! Exact source primitives evaluated as L² representatives on the same
tape. This is the call-site for the ideal-row premise of FreshCubeResidual. -/
namespace ColdStartV13.FreshBanachIdealRead

open MeasureTheory Set Function Filter
open ColdStartV13.FreshBanachPrimitive ColdStartV13.FreshCubeResidual
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid
open scoped ENNReal Interval
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
abbrev cubeSet : Set (ℝ×(ℝ×ℝ)) := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

section
variable (H : Measure Ω) [IsProbabilityMeasure H]

set_option maxHeartbeats 1000000 in
/-- The exact six manuscript primitives have the original pathwise
versions, under precisely joint measurability and L² continuity of
the representative profiles. No pathwise envelope is added. -/
theorem primitives_eval (p : ℕ) (R : ℝ) {u v z : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1)
    (F Fz : ℝ→ℝ→ℝ→Lp E 2 H) (f fz : ℝ→ℝ→ℝ→Ω→E)
    (hF : ContinuousOn (fun q : ℝ×(ℝ×ℝ) => F q.1 q.2.1 q.2.2) cubeSet)
    (hFz : ContinuousOn (fun q : ℝ×(ℝ×ℝ) => Fz q.1 q.2.1 q.2.2) cubeSet)
    (hf : StronglyMeasurable (fun q : ℝ×(ℝ×(ℝ×Ω)) => f q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hfz : StronglyMeasurable (fun q : ℝ×(ℝ×(ℝ×Ω)) => fz q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hR : ∀ w y x, (w,y,x)∈cubeSet → ⇑(F w y x)=ᵐ[H] f w y x)
    (hRz : ∀ w y x, (w,y,x)∈cubeSet → ⇑(Fz w y x)=ᵐ[H] fz w y x) :
    let P := primitives p R F Fz u v z
    let Q := fun ω => primitives p R
      (fun w y x => f w y x ω) (fun w y x => fz w y x ω) u v z
    (⇑P.d₀=ᵐ[H] fun ω => (Q ω).d₀) ∧ (⇑P.d₁=ᵐ[H] fun ω => (Q ω).d₁) ∧
    (⇑P.dv=ᵐ[H] fun ω => (Q ω).dv) ∧ (⇑P.du=ᵐ[H] fun ω => (Q ω).du) ∧
    (⇑P.gd=ᵐ[H] fun ω => (Q ω).gd) ∧ (⇑P.zv=ᵐ[H] fun ω => (Q ω).zv) := by
  intro P Q
  have h0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hm : (1/2:ℝ)∈Icc 0 1 := ⟨by norm_num,by norm_num⟩
  have hor (w b x : ℝ) (hw : w∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1)
      (hx : x∈Icc (0:ℝ) 1) :
      ⇑(∫ y in (0:ℝ)..b, gradeWeight p R y • F w y x) =ᵐ[H] fun ω =>
        ∫ y in (0:ℝ)..b, gradeWeight p R y • f w y x ω := by
    have hMc : AEStronglyMeasurable (uncurry (fun y => f w y x))
        ((volume.restrict (uIoc (0:ℝ) b)).prod H) :=
      (hf.comp_measurable (by fun_prop : Measurable (fun q : ℝ×Ω => (w,q.1,x,q.2)))).aestronglyMeasurable
    refine coe_weighted_interval_ae H 0 b _ _ _ (grade_cont p R).continuousOn ?_ hMc ?_
    · refine hF.comp (by fun_prop : ContinuousOn (fun y : ℝ => (w,y,x)) (uIcc 0 b))
        (fun y hy => ⟨hw,?_,hx⟩)
      rw [uIcc_of_le hb.1] at hy
      exact ⟨hy.1,hy.2.trans hb.2⟩
    · filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_uIoc] with y hy
      rw [uIoc_of_le hb.1] at hy
      exact hR w y x ⟨hw,⟨hy.1.le,hy.2.trans hb.2⟩,hx⟩
  have ver (w y b : ℝ) (hw : w∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
      (hb : b∈Icc (0:ℝ) 1) :
      ⇑(∫ x in (0:ℝ)..b, F w y x) =ᵐ[H] fun ω => ∫ x in (0:ℝ)..b, f w y x ω := by
    refine coe_interval_ae H 0 b _ _ ?_ ?_ ?_
    · apply ContinuousOn.intervalIntegrable
      refine hF.comp (by fun_prop : ContinuousOn (fun x : ℝ => (w,y,x)) (uIcc 0 b))
        (fun x hx => ⟨hw,hy,?_⟩)
      rw [uIcc_of_le hb.1] at hx
      exact ⟨hx.1,hx.2.trans hb.2⟩
    · exact (hf.comp_measurable (by fun_prop :
        Measurable (fun q : ℝ×Ω => (w,y,q.1,q.2)))).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_uIoc] with x hx
      rw [uIoc_of_le hb.1] at hx
      exact hR w y x ⟨hw,hy,⟨hx.1.le,hx.2.trans hb.2⟩⟩
  have clk (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      ⇑(∫ w in (0:ℝ)..u, F w y (1/2)) =ᵐ[H] fun ω => ∫ w in (0:ℝ)..u, f w y (1/2) ω := by
    refine coe_interval_ae H 0 u _ _ ?_ ?_ ?_
    · apply ContinuousOn.intervalIntegrable
      refine hF.comp (by fun_prop : ContinuousOn (fun w : ℝ => (w,y,(1/2:ℝ))) (uIcc 0 u))
        (fun w hw => ⟨?_,hy,hm⟩)
      rw [uIcc_of_le hu.1] at hw
      exact ⟨hw.1,hw.2.trans hu.2⟩
    · exact (hf.comp_measurable (by fun_prop :
        Measurable (fun q : ℝ×Ω => (q.1,y,(1/2:ℝ),q.2)))).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_uIoc] with w hw
      rw [uIoc_of_le hu.1] at hw
      exact hR w y (1/2) ⟨⟨hw.1.le,hw.2.trans hu.2⟩,hy,hm⟩
  have dz :
      ⇑(∫ w in (0:ℝ)..u, ∫ y in (0:ℝ)..1, gradeWeight p R y • Fz w y (1/2)) =ᵐ[H]
        fun ω => ∫ w in (0:ℝ)..u, ∫ y in (0:ℝ)..1, gradeWeight p R y • fz w y (1/2) ω := by
    refine coe_weighted_two_clock_ae H hu.1 zero_le_one (gradeWeight p R)
      (fun w y => Fz w y (1/2)) (fun w y ω => fz w y (1/2) ω) (grade_cont p R).continuousOn ?_ ?_ ?_
    · refine hFz.comp (by fun_prop : ContinuousOn (fun q : ℝ×ℝ => (q.1,q.2,(1/2:ℝ)))
        (Icc 0 u ×ˢ Icc 0 1)) (fun _ hq => ⟨⟨hq.1.1,hq.1.2.trans hu.2⟩,hq.2,hm⟩)
    · exact (hfz.comp_measurable (by fun_prop :
        Measurable (fun q : (ℝ×ℝ)×Ω => (q.1.1,q.1.2,(1/2:ℝ),q.2)))).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      filter_upwards [self_mem_ae_restrict (μ:=(volume : Measure ℝ).prod volume)
        (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
      exact hRz q.1 q.2 (1/2) ⟨⟨hq.1.1.le,hq.1.2.trans hu.2⟩,Ioc_subset_Icc_self hq.2,hm⟩
  refine ⟨hor 0 1 (1/2) h0 h1 hm,hor u 1 (1/2) hu h1 hm,hor u v z hu hv hz,dz,?_,?_⟩
  · exact (Lp.coeFn_sub _ _).trans ((clk 0 h0).sub (clk 1 h1))
  · exact (Lp.coeFn_sub _ _).trans ((ver u 0 z hu h0 hz).sub (ver u 0 (1/2) hu h0 hm))

omit [CompleteSpace E] [IsProbabilityMeasure H] in
/-- Transfer the actual pointwise ideal-read identity to the source
cube exactly. Suitable as the ideal-row premise of the checked nodal
residual bound, including on a mixed retained-history tape. -/
theorem localRead_of_eval (r t θ δ ψ : ℝ)
    (X W G Y : Lp E 2 H) (x w g y : Ω→E)
    (P : Primitives (Lp E 2 H)) (Q : Ω→Primitives E)
    (hX : ⇑X=ᵐ[H] x) (hW : ⇑W=ᵐ[H] w) (hG : ⇑G=ᵐ[H] g) (hY : ⇑Y=ᵐ[H] y)
    (h₀ : ⇑P.d₀=ᵐ[H] fun ω => (Q ω).d₀) (h₁ : ⇑P.d₁=ᵐ[H] fun ω => (Q ω).d₁)
    (hv : ⇑P.dv=ᵐ[H] fun ω => (Q ω).dv) (hu : ⇑P.du=ᵐ[H] fun ω => (Q ω).du)
    (hg : ⇑P.gd=ᵐ[H] fun ω => (Q ω).gd) (hz : ⇑P.zv=ᵐ[H] fun ω => (Q ω).zv)
    (hIdeal : ∀ᵐ ω ∂H, y ω=centerFromPrim r t θ δ ψ (x ω) (w ω) (g ω) (Q ω)) :
    Y=centerFromPrim r t θ δ ψ X W G P := by
  apply Lp.ext
  have hC := coe_localRead_ae H r t θ δ ψ X W G P.d₀ P.d₁ P.dv P.du P.gd P.zv
      x w g _ _ _ _ _ _ hX hW hG h₀ h₁ hv hu hg hz
  filter_upwards [hY,hIdeal,hC] with ω hy hi hc
  exact hy.trans (hi.trans hc.symm)

omit [CompleteSpace E] [NormedSpace ℝ E] in
/-- The accepted force response at a stored ideal center is exactly the
nodal source force in L²; no altered or truncated oracle is inserted. -/
theorem source_nodal_force_eval (p : ℕ) (F : ℝ→ℝ→ℝ→Lp E 2 H)
    (Y : Cube p→Lp E 2 H) (y q : Cube p→Ω→E)
    (force : Cube p→E→E) (a : NNReal)
    (hForce : ∀ i, LipschitzWith a (force i))
    (hY : ∀ i, ⇑(Y i)=ᵐ[H] y i)
    (hQ : ∀ i, ⇑(ColdStartV13.FreshReadoutAlgebra.nodal p F i)=ᵐ[H] q i)
    (hIdeal : ∀ i, ∀ᵐ ω ∂H, force i (y i ω)=q i ω) :
    ∀ i, ColdStartV13.ImplicitRowsL2.lift (hForce i) (Y i) =
      ColdStartV13.FreshReadoutAlgebra.nodal p F i := by
  intro i
  apply Lp.ext
  filter_upwards [ColdStartV13.ImplicitRowsL2.lift_ae (hForce i) (Y i),hY i,hIdeal i,hQ i]
    with ω hl hy hi hq
  exact hl.trans ((congrArg (force i) hy).trans (hi.trans hq.symm))

end
end
end ColdStartV13.FreshBanachIdealRead

#print axioms ColdStartV13.FreshBanachIdealRead.primitives_eval
#print axioms ColdStartV13.FreshBanachIdealRead.localRead_of_eval
#print axioms ColdStartV13.FreshBanachIdealRead.source_nodal_force_eval
