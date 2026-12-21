import ColdStartV13.VisitGaussianActualPostfitLocal

namespace ColdStartV13.VisitGaussianPostfitSameTable
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.QuadratureTensor ColdStartV13.ComparisonTableTree
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSource ColdStartV13.VisitGaussianOrderedCubeTable
open ColdStartV13.ImplicitRowVolterra ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitShift ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientActualEightPortWiring ColdStartV13.VisitGaussianActualPostfitLocal
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitGaussianLocalMismatch
open ColdStartV13.VisitGaussianInitialMismatch (rms)
noncomputable section

/-- A single choice of exact original paths for the entire local conclusion
of Lemma fresh, including simultaneous observation and clock reads. -/
theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{dim:ℕ}(C:Data dim),Amin≤C.A→∀(i:Root C.p)(l:Prefix C.p C.H),
      let r:=radius C.q i.val (List.ofFn l.2)
      let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn l.2)
      let ε:=(base C)⁻¹
      let E:=V (Fin dim)
      let γ:=Measure.prod (stdGaussian E) (stdGaussian E)
      ∃ A φ Ψ,SmoothGenuine C r A φ Ψ ∧ ∀x:E,
        ∃Y Q:Cube C.p→GainInput (J:=Bool) (ι:=Fin dim)→C(UnitInterval,E),
        (∀j y,Y j y=affine r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) y+
          orderedOp r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) (Q j y)) ∧
        (∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
          (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u)) ∧
        (∀j:Cube C.p,
          let P:=table Y r x (Ψ x)
          let D:=nodeError (r:=r) C.frame x P j
          let DC:=fun z:E×E=>C.frame.localSolve r hr.1 hr.2 x z.1 z.2 j-P j z
          let DQ:=fun z:E×E=>actualForce C.frame hr.1 hr.2 (x,z) j-table Q r x (Ψ x) j z
          (MemLp D 2 γ ∧ rms γ D≤ε^target) ∧
          (MemLp DC 2 γ ∧ rms γ DC≤ε^target) ∧
          (MemLp DQ 2 γ ∧ rms γ DQ≤ε^target)) ∧
        (∀u∈unit,
          (∀dot b term:Bool,let H:=clockError C hr.1 hr.2 x (φ x) (Ψ x) u dot b term
             MemLp H 2 γ ∧ rms γ H≤ε^target) ∧
          (∀v∈unit,∀c∈unit,∀b:Bool,let H:=thetaError C hr.1 hr.2 x A (Ψ x) u v c b
             MemLp H 2 γ ∧ rms γ H≤ε^target)):=by
  let B:=target+2
  let Araw:=max 8040 (2*(2*(B+8)+3)+1)
  obtain ⟨Ac,HC⟩:=VisitGaussianNativePostfitChild.actual target
  refine ⟨max Ac Araw,?_⟩
  intro d C hA i l r hr ε E γ
  have hC:Ac≤C.A:=(le_max_left _ _).trans hA
  have hN:Araw≤C.A:=(le_max_right _ _).trans hA
  have ha:8040≤C.A:=(le_max_left _ _).trans hN
  have hb:2*(2*(B+8)+3)+1≤C.A:=(le_max_right _ _).trans hN
  obtain ⟨A,φ,Ψ,HG,H⟩:=HC C hC i l
  refine ⟨A,φ,Ψ,HG,?_⟩
  intro x
  obtain ⟨Y,Q,hY,hQ,Hnode⟩:=H x
  refine ⟨Y,Q,hY,hQ,Hnode,?_⟩
  have hD:2≤base C:=(list_budget C i l).1
  have hε:0≤ε:=inv_nonneg.mpr ((by norm_num:(0:ℝ)≤2).trans hD)
  have hε2:ε≤1/2:=by
    rw [one_div]
    exact (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) hD) (by norm_num)).2 hD
  have hrate:ε^B+(ε^B+ε^B)/3≤ε^target:=by
    have hd:4*ε^B≤ε^target:=by
      dsimp only [B]
      rw [pow_add,←mul_assoc]
      calc _≤(4*ε^target)*(1/2:ℝ)^2:=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε hε2 2) (by positivity)
           _=_:=by ring
    linarith only [hd,pow_nonneg hε B]
  have HT:=on_table C i l B ha hb A φ Ψ HG x Y Q hY hQ
  intro u hu
  refine ⟨?_,?_⟩
  · intro dot b term D
    exact ⟨((HT u hu).1 dot b term).1,((HT u hu).1 dot b term).2.trans hrate⟩
  · intro v hv c hc b D
    exact ⟨((HT u hu).2 v hv c hc b).1,((HT u hu).2 v hv c hc b).2.trans hrate⟩
end
end ColdStartV13.VisitGaussianPostfitSameTable

#print axioms ColdStartV13.VisitGaussianPostfitSameTable.actual
