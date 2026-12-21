import ColdStartV13.V13SignedAngularFieldOperatorBundle
import ColdStartV13.V13SignedAngularShapePrefixBundle
import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.V13SignedAngularQuantitativeTerminalBundle
import ColdStartV13.V13SignedAngularQualifierBundle
import ColdStartV13.V13SignedAngularGeometryBridgeBundle
import ColdStartV13.V13SignedAngularProductBundle
import ColdStartV13.V13SignedAngularPhysicalAtomsBundle

section
-- Module fragment vertex_banks
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularPhysicalExpressionGrade
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularMatrixBanks
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularPhysicalGradTape
open ColdStartV13.SignedAngularTrueOperators ColdStartV13.SignedAngularTwoLegGrade
open ColdStartV13.SignedAngularGradeFromBanks ColdStartV13.SignedAngularInverseSpatialBank
open ColdStartV13.SignedAngularAtomicQual ColdStartV13.SignedAngularUniformMat
open ColdStartV13.SignedAngularUniformJet ColdStartV13.VisitGaussianInverseSlots
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularVertexBanks
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

/-- An actual leaf is upgraded from pointwise all-split banks to the
fully random all-cuts carried estimate plus a separate qualitative
uniform growth certificate, at the same original external center. -/
theorem vertex_of_banks {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  {hS:IsOpen chartDomain} {z r ρ Λ C D:ℝ} (hz:∀w:X,(z,w)∈chartDomain)
    (hρ:0<ρ) (hΛ:0<Λ) (hC:0<C) (hD:0<D) (hDΛ:D≤Λ)
    (L:ℕ) (hΛs:∀s:ℕ,s≤2*L→2*(s:ℝ)*D≤Λ) (x:E) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (hSmooth:∀b u,Smooth (viewAt z U b u))
    (hRaw:∀b u w n,n≤2*L→Split (jetMatrix ρ w (viewAt z U b u) n) (C*D^n))
    (hUniform:∀n:ℕ,∃C:ℝ,0≤C ∧ ∀b u w,Split (jetMatrix ρ w (viewAt z U b u) n) C):
    Vertex (real_readout hS z hz r ρ) Λ L x U 0 (2*C):=by
  refine ⟨fun b i j=>?_, fun b u=>?_⟩
  · change UJet (fun t=>clipped (viewAt z U) b t i j)
    have hSmooth₀:∀t:ℝ,Smooth (clipped (viewAt z U) b t):=fun t=>hSmooth b _
    refine ⟨fun t=>hSmooth₀ t i j,fun ds=>?_⟩
    have H(n:ℕ):∃ C:ℝ,0≤C ∧ ∀t w,Split (jetMatrix ρ w (clipped (viewAt z U) b t) n) C:=by
      obtain ⟨c,hc,H⟩:=hUniform n
      exact ⟨c,hc,fun t w=>H b _ w⟩
    exact uniform_from_banks ρ hρ (clipped (viewAt z U) b) hSmooth₀ H 1 ds i j
  · change Grade ρ Λ L 0 (2*C) (viewAt z U b u) x
    exact from_banks hρ.le hρ (le_refl _) hC hD hΛ _ (hSmooth b u) x L hΛs hDΛ (hRaw b u)

theorem vertex_constant {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  {hS:IsOpen chartDomain} {z r ρ Λ C:ℝ} (hz:∀w:X,(z,w)∈chartDomain)
    (hρ:0<ρ) (hΛ:1≤Λ) (hC:0<C)
    (L:ℕ) (hΛs:∀s:ℕ,s≤2*L→2*(s:ℝ)≤Λ) (x:E) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (V:P) (hV:∀w:X,U (z,w)=V) (hNorm:∀b u,‖EAt b u V‖≤C):
    Vertex (real_readout hS z hz r ρ) Λ L x U 0 (2*C):=by
  have hE(b:Bool)(u:UnitInterval):viewAt z U b u=entries (fun w:X=>EAt b u V):=by
    funext i j w
    rw [←readEntry b u z U i j w]
    rw [hV w]
    cases b <;> rfl
  have hK(b:Bool)(u:UnitInterval)(w:X)(n:ℕ):
      Split (jetMatrix ρ w (viewAt z U b u) n) C:=by
    rw [hE]
    exact const_split ρ hρ.le (EAt b u V) w (hNorm b u) n
  apply vertex_of_banks hz hρ (zero_lt_one.trans_le hΛ) hC (D:=1) zero_lt_one hΛ L
    (fun s hs=>by simpa only [mul_one] using hΛs s hs) x U
  · intro b u
    rw [hE]
    exact entry_smooth contDiff_const
  · intro b u w n hn
    simpa only [one_pow,mul_one] using hK b u w n
  · intro n
    exact ⟨C,hC.le,fun b u w=>hK b u w n⟩

end
end ColdStartV13.SignedAngularVertexBanks
#print axioms ColdStartV13.SignedAngularVertexBanks.vertex_of_banks
#print axioms ColdStartV13.SignedAngularVertexBanks.vertex_constant

end

section
-- Module fragment common_atom_price
open ColdStartV13.SignedAngularNumericGrade
open ColdStartV13.SignedAngularTwoLegGrade ColdStartV13.SignedAngularPhysicalExpressionGrade
open ColdStartV13.GaussianSobolev
namespace ColdStartV13.SignedAngularCommonAtomPrice
noncomputable section

def atomPrice (L:ℕ):ℝ:=2*b L+8

theorem basic_ceilings (L:ℕ):
    0<atomPrice L ∧ 2*b L≤atomPrice L ∧ 8≤atomPrice L ∧
      atomPrice L≤bound L ∧ b L≤ inverseBase L ∧ 1≤ inverseBase L:=by
  have hb:128≤b L:=by unfold b;linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hi:b L≤ inverseBase L:=by
    unfold inverseBase
    calc
      _≤2*b L:=by linarith
      _≤2*b L*((2*L:ℕ)+1):=le_mul_of_one_le_right (by positivity) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) L])
      _≤_:=le_mul_of_one_le_right (by positivity) (by linarith)
  have hi1:1≤ inverseBase L:=(by linarith only [hb] : (1:ℝ)≤b L).trans hi
  have hww:4*b L≤weight L:=by
    unfold weight
    have hL:1≤(L:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) L]
    calc
      _≤4*inverseBase L:=mul_le_mul_of_nonneg_left hi (by norm_num)
      _=4*1*inverseBase L:=by ring
      _≤_:=by gcongr
  have H:=grade_compatible L
  exact ⟨by unfold atomPrice;linarith,by unfold atomPrice;linarith,by unfold atomPrice;linarith,
    (show atomPrice L≤4*b L by unfold atomPrice;linarith).trans (hww.trans H.2.2.2.2.2.1),hi,hi1⟩

theorem atom_weight_b (L s:ℕ) (hs:s≤2*L):2*(s:ℝ)*b L≤weight L:=
  (mul_le_mul_of_nonneg_left (basic_ceilings L).2.2.2.2.1 (by positivity)).trans
    ((grade_compatible L).2.2.2.1 s hs)

theorem atom_weight_one (L s:ℕ) (hs:s≤2*L):2*(s:ℝ)≤weight L:=by
  have H:=mul_le_mul_of_nonneg_left (basic_ceilings L).2.2.2.2.2 (show 0≤2*(s:ℝ) by positivity)
  simpa only [mul_one] using H.trans ((grade_compatible L).2.2.2.1 s hs)

end
end ColdStartV13.SignedAngularCommonAtomPrice
#print axioms ColdStartV13.SignedAngularCommonAtomPrice.basic_ceilings

end

section
-- Module fragment actual_leaf_budget
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularVertexBanks
open ColdStartV13.SignedAngularPhysicalExpressionGrade ColdStartV13.SignedAngularTrueOperators
open ColdStartV13.SignedAngularGradeProduct ColdStartV13.SignedAngularUniformMat
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularMatrixBanks
open ColdStartV13.SignedAngularPhysicalGradTape ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularTapeRealReadout ColdStartV13.SignedAngularNumericGrade
open ColdStartV13.SignedAngularCommonAtomPrice ColdStartV13.SignedAngularTwoLegGrade
open ColdStartV13.SignedAngularBranching (Atom)
open ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularActualLeafBudget
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path

/-- The budgets are assigned to the original factors, not estimated
after creating a dense ambient tensor. -/
def atomBase (L:ℕ):Atom→ℝ
  | .B=>2*b L
  | .Bt=>2*b L
  | _=>8

theorem atomBase_pos (L:ℕ) (a:Atom):0<atomBase L a ∧ atomBase L a≤bound L:=by
  have H:=basic_ceilings L
  have hb:0<2*b L:=by unfold b;positivity
  cases a <;> simp only [atomBase]
  all_goals first
    | exact ⟨hb,H.2.1.trans H.2.2.2.1⟩
    | exact ⟨by norm_num,H.2.2.1.trans H.2.2.2.1⟩

theorem transpose_vertex {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  {hS:IsOpen chartDomain} {z r ρ C:ℝ} (hz:∀w:X,(z,w)∈chartDomain) (L:ℕ) (x:E) (U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (H:Vertex (real_readout hS z hz r ρ) (weight L) L x U 0 C):
    Vertex (real_readout hS z hz r ρ) (weight L) L x (transposeField U) 0 C:=by
  refine ⟨?_,?_⟩
  · intro b i j
    change SignedAngularUniformJet.UJet (fun t=>clipped (viewAt z (transposeField U)) b t i j)
    have HV:SignedAngularUniformJet.UJet (fun t=>clipped (viewAt z U) b t j i):=H.qual b j i
    simpa only [clipped,read_transpose_field,tr] using HV
  · intro b u
    change Grade ρ (weight L) L 0 C (viewAt z (transposeField U) b u) x
    rw [read_transpose_field]
    exact transpose_grade (H.grade b u)

/-- Join the literal packed B and J donors and the fixed gain/tangent
readouts into the production grammar. The arbitrary spatial banks for
qualitative Gaussian integration are supplied at their own orders;
only the displayed finite-order budgets enter the numerical count. -/
theorem all_atoms {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  {hS:IsOpen chartDomain} {z r ρ:ℝ} (hz:∀w:X,(z,w)∈chartDomain) (hρ:0<ρ) (L:ℕ) (x:E)
    (a:Atom→(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (hBt:a .Bt=transposeField (a .B)) (hJt:a .Jt=transposeField (a .J))
    (hGain:∀n,a (.gainT n)=transposeField (a (.gain n)))
    (hTangent:∀n,a (.tangentT n)=transposeField (a (.tangent n)))
    (hCenter:a .centerT=transposeField (a .center))
    (hB:Vertex (real_readout hS z hz r ρ) (weight L) L x (a .B) 0 (2*b L))
    (hJ:Vertex (real_readout hS z hz r ρ) (weight L) L x (a .J) 0 8)
    (hFixed:∀n,(∃V:P,(∀w:X,a (.gain n) (z,w)=V) ∧ ∀b u,‖EAt b u V‖≤4) ∧
      (∃V:P,(∀w:X,a (.tangent n) (z,w)=V) ∧ ∀b u,‖EAt b u V‖≤4))
    (hCent:∃V:P,(∀w:X,a .center (z,w)=V) ∧ ∀b u,‖EAt b u V‖≤4)
    (hOne:∃V:P,(∀w:X,a .fixed (z,w)=V) ∧ ∀b u,‖EAt b u V‖≤4):
    ∀k,Vertex (real_readout hS z hz r ρ) (weight L) L x (a k) 0 (atomBase L k):=by
  have hx:∀U:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain),(∃V:P,(∀w:X,U (z,w)=V) ∧ ∀b u,‖EAt b u V‖≤4)→
      Vertex (real_readout hS z hz r ρ) (weight L) L x U 0 8:=by
    intro U H
    obtain ⟨V,hV,hNorm⟩:=H
    simpa only [show (2:ℝ)*4=8 by norm_num] using
      vertex_constant (hS:=hS) (r:=r) hz hρ (grade_compatible L).1 (by norm_num:0<(4:ℝ)) L
        (atom_weight_one L) x U V hV hNorm
  intro k
  cases k with
  | B=>exact hB
  | Bt=>rw [hBt]; exact transpose_vertex hz L x _ hB
  | J=>exact hJ
  | Jt=>rw [hJt]; exact transpose_vertex hz L x _ hJ
  | gain n=>exact hx _ (hFixed n).1
  | gainT n=>rw [hGain]; exact transpose_vertex hz L x _ (hx _ (hFixed n).1)
  | tangent n=>exact hx _ (hFixed n).2
  | tangentT n=>rw [hTangent]; exact transpose_vertex hz L x _ (hx _ (hFixed n).2)
  | center=>exact hx _ hCent
  | centerT=>rw [hCenter]; exact transpose_vertex hz L x _ (hx _ hCent)
  | fixed=>exact hx _ hOne
end
end ColdStartV13.SignedAngularActualLeafBudget
#print axioms ColdStartV13.SignedAngularActualLeafBudget.transpose_vertex
#print axioms ColdStartV13.SignedAngularActualLeafBudget.all_atoms
end
