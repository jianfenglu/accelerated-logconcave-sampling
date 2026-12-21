
import ColdStartV13.VisitCoefficientResidualSpareDefect
import ColdStartV13.VisitCoefficientActualEightPortWiring
namespace ColdStartV13.VisitCoefficientResidualDyadic
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift ColdStartV13.Quadrature
open ColdStartV13.QuadratureError ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficientDerivativeFixture ColdStartV13.VisitCoefficientScheduledRawDerivative
open ColdStartV13.VisitCoefficientAllClockRows ColdStartV13.VisitCoefficientNativePortPipeline ColdStartV13.VisitCoefficientNativePortEnd
open ColdStartV13.VisitCoefficientLocalCPrecision ColdStartV13.VisitCoefficientNativeValueRows
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientActualEightPortWiring
open ColdStartV13.VisitCoefficientRawRatePieces ColdStartV13.VisitGaussianInitialMismatch
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem numeric {ε a:ℝ} (hε:0≤ε) (hε1:ε≤1/2) (ha:0≤a) (ha1:a≤1) (B:ℕ):
    let e:=ε^(B+5)
    2*((1/2:ℝ)*a)^2*(2*e)^2+2*(2*e)^2≤ε^B :=by
  intro e
  have εone:ε≤1:=hε1.trans (by norm_num)
  have e0:0≤e:=pow_nonneg hε _
  have e1:e≤1/32:=calc
      e≤ε^5:=pow_le_pow_of_le_one hε εone (by omega)
      _≤_:=by simpa only [show (1/2:ℝ)^5=1/32 by norm_num] using pow_le_pow_left₀ hε hε1 5
  have a1:a^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ ha ha1 2
  calc 2*((1/2:ℝ)*a)^2*(2*e)^2+2*(2*e)^2≤10*e^2:=by
        nlinarith only [mul_le_mul_of_nonneg_right a1 (sq_nonneg e)]
     _≤e:=by nlinarith only [mul_le_mul_of_nonneg_right e1 e0,e0]
     _≤_:=pow_le_pow_of_le_one hε εone (by omega)

set_option maxHeartbeats 400000 in
theorem from_real_defects (B:ℕ) (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H)
    (term:Bool) (x:E):
    let r:=radius C.q i.val (List.ofFn a.2)
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let ε:= (base C)⁻¹
    let δ:=ε^(B+5+8)
    ∀A φ Ψ,SmoothGenuine C r A φ Ψ →
      let F:=Frows C r A (Ψ x) x
      let Dv:=fun t v c=>Qval C.p F t v c-F t v c
      let Dz:=fun t v=>Qtilt C.p F t v-DZ C r A (Ψ x) x t v
      (∀t∈unit,∀v∈unit,∀c∈unit,MemLp (Dv t v c) 2 Γ ∧ rms Γ (Dv t v c)≤δ)→
      (∀t∈unit,∀v∈unit,MemLp (Dz t v) 2 Γ ∧ rms Γ (Dz t v)≤δ)→
      VisitCoefficientLocalZeroResidual.fibre C u i a term x≤ENNReal.ofReal (ε^B):=by
  intro r Γ ε δ A φ Ψ HG F Dv Dz HV HZ
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let t:ℝ:=u i a
  let e:=ε^(B+5)
  have ht:t∈unit:=(u i a).property
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have h1:(1:ℝ)∈unit:=by norm_num [unit]
  have hc:(1/2:ℝ)∈unit:=by norm_num [unit]
  have D:2≤base C:=(list_budget C i a).1
  have Dp:0<base C:=lt_of_lt_of_le (by norm_num) D
  have ε0:0≤ε:=inv_nonneg.mpr Dp.le
  have ε2:ε≤1/2:=by simpa only [one_div] using (inv_le_inv₀ Dp (by norm_num:(0:ℝ)<2)).2 D
  have e0:0≤e:=pow_nonneg ε0 _
  have δ0:0≤δ:=pow_nonneg ε0 _
  have δle:δ≤e:=pow_le_pow_of_le_one ε0 (ε2.trans (by norm_num)) (by omega)
  obtain ⟨hG,hA,hEven,hP,hφ⟩:=HG
  have H:=VisitCoefficientScheduledValuePrice.price C hr.1 A φ Ψ hG hA hP hEven hφ x δ0 δ0 HV HZ
  obtain ⟨hW,hSpare,_⟩:=VisitCoefficientAnalyticAbsorption.actual C i a (B+5) δ δ δ0 δ0 le_rfl le_rfl
  have hW' : ∀s∈unit,∀v∈unit,∀c∈unit,MemLp (werr C r x (Ψ x) A s v c) 2 Γ ∧ rms Γ (werr C r x (Ψ x) A s v c)≤e:=by
    intro s hs v hv c hc
    have h:=(H s hs v hv c hc).1
    exact ⟨h.1,h.2.trans (by simpa only [R,mul_assoc] using hW)⟩
  have hG'(j:Cube C.p):MemLp (gerr C r x (Ψ x) A j) 2 Γ ∧ rms Γ (gerr C r x (Ψ x) A j)≤e:=by
    rw [gerr_eq]
    have h:=(H _ (node_mem_unitInterval ((2^C.p)^2) j.1) 0 h0 _ (node_mem_unitInterval (2^C.p) j.2.2)).2
    exact ⟨h.1,h.2.trans (by change (1/2:ℝ)*(2*δ)+(2*r*((C.q^2)^2/(C.L:ℝ)))*δ≤e; nlinarith only [hSpare])⟩
  have Wnode(j:Cube C.p):=hW' _ (node_mem_unitInterval ((2^C.p)^2) j.1)
    _ (node_mem_unitInterval (2^C.p) j.2.1) _ (node_mem_unitInterval (2^C.p) j.2.2)
  obtain ⟨Y,Q,hY,hQ,_⟩:=VisitCoefficientGaussianNodeTransfer.native C hr.1 hr.2 x
  have HP:=VisitCoefficientLocalCPrecision.actual C hr.1 hr.2 x Y Q hY hQ (Ψ x) A hG.1 hG.2.1
    (fun s hs=>((hG.2.2.2 x).2 s hs).1) e e e0 e0 hW' hG' t ht
  have HP':MemLp (VisitCoefficientResidualTwoPorts.posErr C hr.1 hr.2 x t (φ x) (Ψ x)) 2 Γ ∧
      rms Γ (VisitCoefficientResidualTwoPorts.posErr C hr.1 hr.2 x t (φ x) (Ψ x))≤2*e:=by
    unfold VisitCoefficientResidualTwoPorts.posErr
    simp only [hG.2.2.1 x]
    exact ⟨HP.1,HP.2.trans (by linarith only [e0])⟩
  obtain ⟨_,_,_,_,_,_,hF⟩:=known C hr.1 A φ Ψ hG hA hP hEven (fun y=>(hφ y).1) x
  have HS:=VisitCoefficientResidualSpareDefect.price C r x (φ x) A (Ψ x) t δ
    (fun z=>hF (Ψ x t z)) (HV t ht 0 h0 (1/2) hc) (HV t ht 1 h1 (1/2) hc)
  have Ha:=VisitCoefficientAllPortFeedback.actual C hr.1 hr.2 x Y Q hY hQ (Ψ x) A hG.1 hG.2.1
    (fun s hs=>((hG.2.2.2 x).2 s hs).1) e e e0 e0 t ht true true true
    (observe (φ x) (Ψ x) (vec C r A x (φ x)) t true true true) δ Wnode hG' HS.1 HS.2
  have HS':MemLp (VisitCoefficientResidualTwoPorts.spareErr C hr.1 hr.2 x t (φ x) (Ψ x)) 2 Γ ∧
      rms Γ (VisitCoefficientResidualTwoPorts.spareErr C hr.1 hr.2 x t (φ x) (Ψ x))≤2*e:=by
    rw [VisitCoefficientResidualTwoPorts.spare_exact C hr.1 hr.2 x t (φ x) A (Ψ x)]
    exact ⟨Ha.1,Ha.2.trans (by linarith only [δle,e0])⟩
  exact (VisitCoefficientResidualTwoPorts.paid C u i a term x (φ x) (Ψ x) (2*e) (2*e) HP' HS').trans
    (ENNReal.ofReal_le_ofReal (numeric ε0 ε2 C.pars.1.le C.pars.2.1 B))
end
end ColdStartV13.VisitCoefficientResidualDyadic
#print axioms ColdStartV13.VisitCoefficientResidualDyadic.from_real_defects

