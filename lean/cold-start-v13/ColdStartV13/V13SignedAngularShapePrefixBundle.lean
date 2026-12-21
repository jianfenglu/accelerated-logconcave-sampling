import Mathlib.Tactic.NoncommRing
import ColdStartV13.V13SignedAngularExactTape
import ColdStartV13.V13SignedAngularBranching
import ColdStartV13.V13SignedAngularTreePrice
import ColdStartV13.V13SignedAngularProductBundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import ColdStartV13.V13SignedAngularAxisPrefixBundle

section
-- module fragment ActualTerms
open ColdStartV13.SignedAngularExactTape ColdStartV13.SignedAngularDerivativeTree
open ColdStartV13.SignedAngularBranching (Atom)
namespace ColdStartV13.SignedAngularActualTerms
noncomputable section
abbrev T:=Expr Atom
def atom:=Expr.atom (A:=Atom)

def fold : List T→T
  | []=>atom .fixed
  | [x]=>x
  | x::y::s=>.product x (fold (y::s))

def source : List T :=
  [fold [atom .B,atom .J,atom .center,atom (.tangentT 0),atom .Jt],
   fold [atom .B,.integral (fold [atom .J,atom (.tangent 0),atom .B,atom .J,atom .center,atom (.gainT 0),atom .Jt])],
   fold [atom .fixed,atom .B,.integral (fold [atom .J,atom (.gain 0),atom .B,atom .J,atom .center,atom (.tangentT 0),atom .Jt])]]

def adjSource : List T :=
  [fold [atom .J,atom (.tangent 0),atom .centerT,atom .Jt,atom .Bt],
   fold [.integral (fold [atom .J,atom (.gain 0),atom .centerT,atom .Jt,atom .Bt,atom (.tangentT 0),atom .Jt]),atom .Bt],
   fold [.integral (fold [atom .J,atom (.tangent 0),atom .centerT,atom .Jt,atom .Bt,atom (.gainT 0),atom .Jt]),atom .Bt,atom .fixed]]

def diffAtom : Atom→List T
 | .B=>source.map Expr.gradDiv
 | .Bt=>adjSource.map Expr.adjGradDiv
 | .J=>[fold [atom .J,.integral (fold [atom (.gain 1),atom .B]),atom .J]] ++
      source.map (fun P=>fold [atom .J,.integral (fold [atom (.gain 0),.gradDiv P]),atom .J])
 | .Jt=>[fold [atom .Jt,.integral (fold [atom .Bt,atom (.gainT 1)]),atom .Jt]] ++
      adjSource.map (fun P=>fold [atom .Jt,.integral (fold [.adjGradDiv P,atom (.gainT 0)]),atom .Jt])
 | .gain n=>[atom (.gain (n+1))]
 | .gainT n=>[atom (.gainT (n+1))]
 | .tangent n=>[atom (.tangent (n+1))]
 | .tangentT n=>[atom (.tangentT (n+1))]
 | .center=>[]
 | .centerT=>[]
 | .fixed=>[]

theorem erase_atoms (a:Atom):(diffAtom a).map erase=ColdStartV13.SignedAngularBranching.dAtoms a:=by cases a <;> rfl
theorem erase_source : source.map erase=ColdStartV13.SignedAngularBranching.source:=rfl

variable {R:Type*} [Ring R]

def value (a:Atom→R) (I G H:R→+R) :R:=(source.map (eval a I G H)).sum
def valueAdj (a:Atom→R) (I G H:R→+R) :R:=(adjSource.map (eval a I G H)).sum

/-- Noncommutative physical rules: dB is ∇δF*, and dJ is J
times the integral of d(ġB) times J. I includes the fixed radius
r on each actual ordered prefix. The two orientations of divergence
remain distinct throughout every auxiliary adjoint branch. -/
structure Rules (a:Atom→R) (I G H D:R→+R) : Prop where
  B : D (a .B)=G (value a I G H)
  Bt : D (a .Bt)=H (valueAdj a I G H)
  J : D (a .J)=a .J*(I (a (.gain 1)*a .B+a (.gain 0)*D (a .B))*a .J)
  Jt : D (a .Jt)=a .Jt*(I (a .Bt*a (.gainT 1)+D (a .Bt)*a (.gainT 0))*a .Jt)
  gain : ∀ k,D (a (.gain k))=a (.gain (k+1))
  gainT : ∀ k,D (a (.gainT k))=a (.gainT (k+1))
  tangent : ∀ k,D (a (.tangent k))=a (.tangent (k+1))
  tangentT : ∀ k,D (a (.tangentT k))=a (.tangentT (k+1))
  center : D (a .center)=0
  centerT : D (a .centerT)=0
  fixed : D (a .fixed)=0

private theorem map_mul_left_sum {α:Type*} (I:R→+R) (q:R) (l:List α) (f:α→R):
    I (q*(l.map f).sum)=(l.map (fun t=>I (q*f t))).sum:=by
  calc
    I (q*(l.map f).sum)=I ((l.map (fun t=>q*f t)).sum):=
      congrArg I (List.sum_map_mul_left l f q).symm
    _=(l.map (fun t=>I (q*f t))).sum:=by
      simpa only [List.map_map,Function.comp_def] using map_list_sum I (l.map (fun t=>q*f t))

private theorem map_mul_right_sum {α:Type*} (I:R→+R) (q:R) (l:List α) (f:α→R):
    I ((l.map f).sum*q)=(l.map (fun t=>I (f t*q))).sum:=by
  calc
    I ((l.map f).sum*q)=I ((l.map (fun t=>f t*q)).sum):=
      congrArg I (List.sum_map_mul_right l f q).symm
    _=(l.map (fun t=>I (f t*q))).sum:=by
      simpa only [List.map_map,Function.comp_def] using map_list_sum I (l.map (fun t=>f t*q))

theorem actual_atom_rule (a:Atom→R) (I G H D:R→+R) (h:Rules a I G H D) (b:Atom):
    D (a b)=((diffAtom b).map (eval a I G H)).sum:=by
  cases b with
  | B=>
    rw [h.B,value,diffAtom,List.map_map]
    simp only [Function.comp_def,eval,map_list_sum,List.map_map]
  | Bt=>
    rw [h.Bt,valueAdj,diffAtom,List.map_map]
    simp only [Function.comp_def,eval,map_list_sum,List.map_map]
  | J=>
    rw [h.J,h.B,value]
    simp only [diffAtom,fold,atom,eval,List.map_append,List.map_map,List.map_singleton,List.sum_append,
      List.sum_singleton,Function.comp_def,map_add,map_list_sum,List.sum_map_mul_left,List.sum_map_mul_right]
    rw [map_mul_left_sum]
    noncomm_ring
  | Jt=>
    rw [h.Jt,h.Bt,valueAdj]
    simp only [diffAtom,fold,atom,eval,List.map_append,List.map_map,List.map_singleton,List.sum_append,
      List.sum_singleton,Function.comp_def,map_add,map_list_sum,List.sum_map_mul_left,List.sum_map_mul_right]
    rw [map_mul_right_sum]
    noncomm_ring
  | gain n=>simpa [diffAtom,atom,eval] using h.gain n
  | gainT n=>simpa [diffAtom,atom,eval] using h.gainT n
  | tangent n=>simpa [diffAtom,atom,eval] using h.tangent n
  | tangentT n=>simpa [diffAtom,atom,eval] using h.tangentT n
  | center=>exact h.center
  | centerT=>exact h.centerT
  | fixed=>exact h.fixed

theorem true_angular_expr (a:Atom→R) (I G H D:R→+R) (h:Rules a I G H D)
    (hp:∀x y,D (x*y)=D x*y+x*D y)
    (hI:∀x,D (I x)=I (D x))
    (hG:∀x,D (G x)=G (D x))
    (hH:∀x,D (H x)=H (D x)) (k:ℕ):
    iterate D k (value a I G H)=((iterated diffAtom source k).map (eval a I G H)).sum:=
  exact_iterated diffAtom a I G H D (actual_atom_rule a I G H D h) hp hI hG hH source k

end
end ColdStartV13.SignedAngularActualTerms
#print axioms ColdStartV13.SignedAngularActualTerms.erase_atoms
#print axioms ColdStartV13.SignedAngularActualTerms.true_angular_expr
end


section
-- module fragment InverseRule
namespace ColdStartV13.SignedAngularInverseRule
noncomputable section
variable {R:Type*} [Ring R]

theorem derive_one (D:R→+R) (hdl:∀x y,D (x*y)=D x*y+x*D y):
    D 1=0:=by
  have H:=hdl 1 1
  simp only [mul_one,one_mul] at H
  exact left_eq_add.mp H

theorem derive_inverse (D:R→+R) (hdl:∀x y,D (x*y)=D x*y+x*D y)
    (A J:R) (hAJ:A*J=1) (hJA:J*A=1):
    D J=-(J*(D A*J)):=by
  have he:=hdl A J
  rw [hAJ,derive_one D hdl] at he
  have h:A*D J=-(D A*J):=eq_neg_of_add_eq_zero_right he.symm
  rw [←one_mul (D J),←hJA,mul_assoc,h,mul_neg]

/-- The scaled physical inverse rule uses the true two-leg prefix
operator only once. It introduces one derivative on B or on ġ, not
on the canonical inverse at the same order. -/
theorem derive_physical_inverse (D I:R→+R)
    (hdl:∀x y,D (x*y)=D x*y+x*D y) (hc:∀x,D (I x)=I (D x))
    (A J g B:R) (hA:A=1-I (g*B)) (hAJ:A*J=1) (hJA:J*A=1):
    D J=J*(I (D g*B+g*D B)*J):=by
  rw [derive_inverse D hdl A J hAJ hJA,hA,map_sub,derive_one D hdl,zero_sub,hc,hdl]
  simp only [neg_mul,mul_neg,neg_neg]
end
end ColdStartV13.SignedAngularInverseRule
#print axioms ColdStartV13.SignedAngularInverseRule.derive_physical_inverse
end


section
-- module fragment GeometryRules
open ColdStartV13.SignedAngularExactTape
open ColdStartV13.SignedAngularBranching (Atom)
open ColdStartV13.SignedAngularActualTerms
open ColdStartV13.SignedAngularInverseRule
namespace ColdStartV13.SignedAngularGeometryRules
noncomputable section
variable {R:Type*} [Ring R]

/-- Geometric equalities needed for the physical signed coefficient
word. In particular the inverse-derivative rules are proved from
the exact prefix chart, and are not substituted as extra axioms. -/
structure Geometry (a:Atom→R) (I G H D:R→+R) (A AT:R) : Prop where
  forward : A=1-I (a (.gain 0)*a .B)
  transpose : AT=1-I (a .Bt*a (.gainT 0))
  right_inv : A*a .J=1
  left_inv : a .J*A=1
  right_invT : AT*a .Jt=1
  left_invT : a .Jt*AT=1
  coefficient : D (a .B)=G (value a I G H)
  coefficientT : D (a .Bt)=H (valueAdj a I G H)
  gain : ∀ k,D (a (.gain k))=a (.gain (k+1))
  gainT : ∀ k,D (a (.gainT k))=a (.gainT (k+1))
  tangent : ∀ k,D (a (.tangent k))=a (.tangent (k+1))
  tangentT : ∀ k,D (a (.tangentT k))=a (.tangentT (k+1))
  center : D (a .center)=0
  centerT : D (a .centerT)=0
  fixed : D (a .fixed)=0

theorem actual_signed_geometry (a:Atom→R) (I G H D:R→+R) (A AT:R)
    (h:Geometry a I G H D A AT) (hp:∀x y,D (x*y)=D x*y+x*D y)
    (hI:∀x,D (I x)=I (D x)) (hG:∀x,D (G x)=G (D x)) (hH:∀x,D (H x)=H (D x)) (k:ℕ):
    iterate D k (value a I G H)=((iterated diffAtom source k).map (eval a I G H)).sum:=by
  have hJ:=derive_physical_inverse D I hp hI A (a .J) (a (.gain 0)) (a .B)
    h.forward h.right_inv h.left_inv
  have hJt:=derive_physical_inverse D I hp hI AT (a .Jt) (a .Bt) (a (.gainT 0))
    h.transpose h.right_invT h.left_invT
  rw [h.gain] at hJ
  rw [h.gainT,add_comm] at hJt
  exact true_angular_expr a I G H D
    ⟨h.coefficient,h.coefficientT,hJ,hJt,h.gain,h.gainT,h.tangent,h.tangentT,
      h.center,h.centerT,h.fixed⟩ hp hI hG hH k
end
end ColdStartV13.SignedAngularGeometryRules
#print axioms ColdStartV13.SignedAngularGeometryRules.actual_signed_geometry
end


section
-- module fragment SourceLiteral
open ColdStartV13.SignedAngularActualTerms ColdStartV13.SignedAngularExactTape
open ColdStartV13.SignedAngularBranching (Atom)
namespace ColdStartV13.SignedAngularSourceLiteral
noncomputable section
variable {R:Type*} [Ring R]

/-- The source word is precisely B times the center contribution
plus the two signed skew contributions. I is the original r-scaled
prefix integral; the angle tangent is divided by the frozen ρ²
in the tangent atom rather than estimating an unscaled score. -/
theorem value_eq (a:Atom→R) (I G H:R→+R) (hfix:a .fixed= -1):
    value a I G H=
      a .B*(a .J*a .center*a (.tangentT 0)*a .Jt+
        I (a .J*(a (.tangent 0)*(a .B*a .J*a .center)*a (.gainT 0)
          -a (.gain 0)*(a .B*a .J*a .center)*a (.tangentT 0))*a .Jt)):=by
  let P:=a .J*(a (.tangent 0)*(a .B*a .J*a .center)*a (.gainT 0))*a .Jt
  let Q:=a .J*(a (.gain 0)*(a .B*a .J*a .center)*a (.tangentT 0))*a .Jt
  have hP:a .J*(a (.tangent 0)*(a .B*a .J*a .center)*a (.gainT 0)
          -a (.gain 0)*(a .B*a .J*a .center)*a (.tangentT 0))*a .Jt=P-Q:=by
    dsimp [P,Q]
    noncomm_ring
  rw [hP,map_sub]
  change a .B*(a .J*(a .center*(a (.tangentT 0)*a .Jt)))+
    (a .B*I (a .J*(a (.tangent 0)*(a .B*(a .J*(a .center*(a (.gainT 0)*a .Jt))))))+
      (a .fixed*(a .B*I (a .J*(a (.gain 0)*(a .B*(a .J*(a .center*(a (.tangentT 0)*a .Jt)))))))+0))=_
  rw [show a .J*(a (.tangent 0)*(a .B*(a .J*(a .center*(a (.gainT 0)*a .Jt)))))=P by dsimp [P];noncomm_ring]
  rw [show a .J*(a (.gain 0)*(a .B*(a .J*(a .center*(a (.tangentT 0)*a .Jt)))))=Q by dsimp [Q];noncomm_ring]
  rw [hfix]
  noncomm_ring

end
end ColdStartV13.SignedAngularSourceLiteral
#print axioms ColdStartV13.SignedAngularSourceLiteral.value_eq
end


section
-- module fragment GradedTape
open Set Finset MeasureTheory
open ColdStartV13.SignedAngularExactTape ColdStartV13.SignedAngularDerivativeTree
open ColdStartV13.SignedAngularActualTerms
open ColdStartV13.SignedAngularBranching (Atom signed_tape_shape)
open ColdStartV13.SignedAngularTreePrice
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.SignedAngularCompleteDivergence
namespace ColdStartV13.SignedAngularGradedTape
noncomputable section

theorem erase_step (xs:List T):
    (xs.flatMap (diff diffAtom)).map erase=
      (xs.map erase).flatMap (differentiate ColdStartV13.SignedAngularBranching.dAtoms):=by
  have hh(t:T):(diff diffAtom t).map erase=
      differentiate ColdStartV13.SignedAngularBranching.dAtoms (erase t):=by
    simpa only [show (fun b=>(diffAtom b).map erase)=ColdStartV13.SignedAngularBranching.dAtoms
      from funext erase_atoms] using erase_diff diffAtom t
  induction xs with
  | nil=>rfl
  | cons t xs ih=>simp only [List.flatMap_cons,List.map_append,List.map_cons,hh,ih]

theorem erase_iter (t:T) (k:ℕ):
    (iterated diffAtom [t] k).map erase=
      tape ColdStartV13.SignedAngularBranching.dAtoms (erase t) k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterated,tape,erase_step,ih]

theorem erase_list (xs:List T) (k:ℕ):
    iterated diffAtom xs k=xs.flatMap (fun t=>iterated diffAtom [t] k):=by
  induction k with
  | zero=>induction xs <;> simp_all [iterated]
  | succ k ih=>
    rw [iterated,ih,List.flatMap_assoc]
    rfl

theorem physical_price (base:Atom→ℝ) {pc ic dc C:ℝ} (hC:3≤C)
    (hA:∀j,0≤base j ∧ base j≤C) (hp:0≤pc ∧ pc≤C) (hIntCost:0 ≤ ic ∧ ic ≤ C) (hd:0≤dc ∧ dc≤C)
    (k:ℕ) (hK:((4*(18+32*k):ℕ):ℝ)≤C):
    (((iterated diffAtom source k).map (fun t=>price base pc ic dc (erase t))).sum)≤C^(19+33*k):=by
  have hC₁:1≤C:=by linarith
  have hT(t:T)(ht:t∈source):
      (((iterated diffAtom [t] k).map (fun u=>price base pc ic dc (erase u))).sum)≤C^(18+33*k):=by
    have ht':erase t∈ColdStartV13.SignedAngularBranching.source:=by
      rw [←erase_source]
      exact List.mem_map_of_mem ht
    have hsz: size (erase t)≤18:=(ColdStartV13.SignedAngularBranching.source_sizes _ ht').1
    have hNk:((4*(size (erase t)+k*32):ℕ):ℝ)≤((4*(18+32*k):ℕ):ℝ):=by
      exact_mod_cast Nat.mul_le_mul_left 4 (show size (erase t)+k*32≤18+32*k by omega)
    have H:=tape_price ColdStartV13.SignedAngularBranching.dAtoms 32 4
      ColdStartV13.SignedAngularBranching.step_len ColdStartV13.SignedAngularBranching.step_size
      base hC₁ hA hp hIntCost hd (erase t) k (hNk.trans hK)
    change (((iterated diffAtom [t] k).map ((price base pc ic dc) ∘ erase)).sum)≤_
    rw [←List.map_map,erase_iter]
    apply H.trans
    exact pow_le_pow_right₀ hC₁ (by omega)
  rw [erase_list,list_flatMap_sum]
  let F:=fun t:T=>(((iterated diffAtom [t] k).map (fun u=>price base pc ic dc (erase u))).sum)
  have hsize:source.length=3:=rfl
  have hSum (xs:List T) (H:∀t∈xs,F t≤C^(18+33*k)):
      (xs.map F).sum≤(xs.length:ℝ)*C^(18+33*k):=by
    induction xs with
    | nil=>simp
    | cons t xs ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (add_le_add (H t List.mem_cons_self) (ih fun u hu=>H u (List.mem_cons_of_mem _ hu))).trans_eq (add_comm _ _)
  calc
    _≤(source.length:ℝ)*C^(18+33*k):=hSum source hT
    _=3*C^(18+33*k):=by simp only [hsize,Nat.cast_ofNat]
    _≤C*C^(18+33*k):=mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans hC₁) _)
    _=_:=by rw [show 19+33*k=18+33*k+1 by omega,pow_succ,mul_comm]
end
end ColdStartV13.SignedAngularGradedTape
#print axioms ColdStartV13.SignedAngularGradedTape.physical_price
end


section
-- module fragment NumericGrade
namespace ColdStartV13.SignedAngularNumericGrade
noncomputable section

def b (L:ℕ):ℝ:=128*(2*(L:ℝ)+1)
def inverseBase (L:ℕ):ℝ:=2*b L*((2*L:ℕ)+1)*(1+4*b L)
def weight (L:ℕ):ℝ:=4*((L:ℝ)+1)*inverseBase L
def bound (L:ℕ):ℝ:=2^51*((L:ℝ)+1)^9

theorem grade_compatible (L:ℕ):
    1≤weight L ∧ b L≤weight L ∧ inverseBase L≤weight L ∧
    (∀ s:ℕ,s≤2*L→2*(s:ℝ)*inverseBase L≤weight L) ∧
    3≤bound L ∧ weight L≤bound L ∧
    (22*(L:ℝ)*weight L^2)≤bound L ∧ ((4*(18+32*L):ℕ):ℝ)≤bound L:=by
  let x:ℝ:=(L:ℝ)+1
  have hx:1≤x:=by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hxp:0<x:=zero_lt_one.trans_le hx
  have hb:b L≤256*x:=by dsimp [b,x]; linarith
  have hb₀:128≤b L:=by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hbpos:0<b L:=by unfold b; positivity
  have hq:1≤(((2*L:ℕ):ℝ)+1):=by linarith only [Nat.cast_nonneg (α:=ℝ) (2*L)]
  have hq':(((2*L:ℕ):ℝ)+1)≤2*x:=by push_cast; dsimp [x]; linarith
  have he:1+4*b L≤1025*x:=by linarith
  have hi:inverseBase L≤2^21*x^3:=by
    unfold inverseBase
    calc
      _ ≤ 2*(256*x)*(2*x)*(1025*x):=by gcongr
      _ ≤ _:=by norm_num; nlinarith [pow_nonneg hxp.le 3]
  have hiB:b L ≤ inverseBase L:=by
    unfold inverseBase
    have hk:1≤1+4*b L:=by linarith
    have hh:0≤2*b L:=mul_nonneg (by norm_num) hbpos.le
    calc
      _≤2*b L:=by linarith
      _≤2*b L*((2*L:ℕ)+1):=le_mul_of_one_le_right hh hq
      _≤_:=le_mul_of_one_le_right (mul_nonneg hh (zero_le_one.trans hq)) hk
  have hi₀:1 ≤ inverseBase L:=(by linarith only [hb₀] : (1:ℝ)≤b L).trans hiB
  have hiW:inverseBase L ≤ weight L:=le_mul_of_one_le_left (zero_le_one.trans hi₀) (by linarith)
  have hw:weight L≤2^23*x^4:=by
    dsimp [weight]
    calc
      _ ≤ 4*x*(2^21*x^3):=mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _:=by ring
  have hw₀:1≤weight L:=hi₀.trans hiW
  have hcost:22*(L:ℝ)*weight L^2≤bound L:=by
    calc
      _≤22*x*(2^23*x^4)^2:=by gcongr ; first | exact zero_le_one.trans hw₀ | (dsimp [x];linarith)
      _≤2^51*x^9:=by norm_num; nlinarith [pow_nonneg hxp.le 9]
      _ = _:=rfl
  have hbound:3≤bound L:=by
    unfold bound
    have hn:1≤x^9:=one_le_pow₀ hx
    change 3≤2^51*x^9
    norm_num at *
    linarith
  refine ⟨hw₀,hiB.trans hiW,hiW,?_, hbound,?_,hcost,?_⟩
  · intro s hs
    have hs':(s:ℝ)≤2*(L:ℝ):=by exact_mod_cast hs
    exact mul_le_mul_of_nonneg_right (by change 2*(s:ℝ)≤4*x; dsimp [x]; linarith) (zero_le_one.trans hi₀)
  · refine hw.trans ?_
    change 2^23*x^4≤2^51*x^9
    have hc:(2:ℝ)^23≤(2:ℝ)^51:=by norm_num
    have hpow:x^4≤x^9:=pow_le_pow_right₀ hx (by decide : 4≤9)
    exact mul_le_mul hc hpow (pow_nonneg hxp.le _) (by positivity)
  · push_cast
    change (4:ℝ)*(18+32*(L:ℝ))≤2^51*x^9
    have hA:0≤x^9:=pow_nonneg hxp.le _
    have hB:x≤x^9:=by simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1≤9)
    dsimp [x] at hB
    norm_num at *
    linarith
end
end ColdStartV13.SignedAngularNumericGrade
#print axioms ColdStartV13.SignedAngularNumericGrade.grade_compatible
end



section
-- module fragment GradePrefix
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse ColdStartV13.ClockProductRows
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularJoinLayout
open ColdStartV13.SignedAngularFiberJets ColdStartV13.SignedAngularIntegralFamily ColdStartV13.SignedAngularCompletePrefix
namespace ColdStartV13.SignedAngularGradePrefix
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "W"=>V (Bool×ι)

def integrateMatrix (l b:ℝ) (A:ℝ→Mat K):Mat K:=
  fun i j w=>∫ t in l..b,A t i j w

theorem located_integral (A:ℝ→Mat K) (l b ρ:ℝ) (x:E) (n:ℕ)
    (hF:∀i j k,FiberCN k (fun t=>A t i j)):
    locatedJet (integrateMatrix l b A) ρ x n =
      fun u z=>∫t in l..b,locatedJet (A t) ρ x n u z:=by
  funext u z
  unfold locatedJet matrixTensor jetMatrix jet integrateMatrix
  rw [prefix_derivative _ (hF _ _)]

/-- Taking the actual continuous prefix integral preserves the entire
physical random coefficient grade. The core interchange is not an
assumption of this theorem: it is obtained from the spatial path
fiber regularity of the true integrand. -/
theorem grade_prefix {ρ Λ C:ℝ} (hΛ:0≤Λ) {L m:ℕ} {x:E} {l b:ℝ} (hlb:l≤b) (hbl:b-l≤1)
    (A:ℝ→Mat K) (H:∀t,Grade ρ Λ L m C (A t) x)
    (hF:∀i j k,FiberCN k (fun t=>A t i j))
    (hCut:∀ (j:ℕ) (I O:Type) [Fintype I] [Fintype O] (e:Slots (Fin j)≃O⊕I) (v:I→K) (w:O→K),
      ∀n,FiberCN n (fun t=>layout e (locatedJet (A t) ρ x j) v w))
    (hGrow:∀ (j:ℕ) (I O:Type) [Fintype I] [Fintype O] (e:Slots (Fin j)≃O⊕I) (v:I→K) (w:O→K)
      (r:ℝ) (ds:List (Bool×ι)),UniformGrowth (fun t=>scaledDerivatives r ds
        (layout e (locatedJet (A t) ρ x j) v w))):
    Grade ρ Λ L m C (integrateMatrix l b A) x:=by
  intro j s hjs I O _ _ _ _ _ _ e
  have hE:layout e (locatedJet (integrateMatrix l b A) ρ x j)=
      fun v w z=>∫ t in l..b,layout e (locatedJet (A t) ρ x j) v w z:=by
    rw [located_integral A l b ρ x j hF]
    rfl
  rw [hE]
  exact complete_prefix hΛ s m hlb hbl (fun t=>layout e (locatedJet (A t) ρ x j))
    (fun i j k=>hCut _ _ _ _ i j k) (fun r ds i j=>hGrow _ _ _ _ i j r ds)
    (fun t=>H t _ _ hjs _ _ e)
end
end ColdStartV13.SignedAngularGradePrefix
#print axioms ColdStartV13.SignedAngularGradePrefix.grade_prefix
end


section
-- module fragment FrozenGrowth
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularFiberJets ColdStartV13.SignedAngularCompletePrefix
open ColdStartV13.SignedAngularIntegralFamily ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.ImplicitRowBlockLift
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.SignedAngularFrozenGrowth
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "K"=>Option Bool×ι
local notation "N"=>Bool×ι
local notation "X"=>V K

theorem derivative_pull (ρ:ℝ) (x:E) (f:X→ℝ) (hf:ContDiff ℝ ∞ f) (l:List N):
    scaledDerivatives ρ l (f ∘ pull x)=
      (scaledDerivatives ρ (l.map twoCoordinates) f) ∘ pull x:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    funext z
    simp only [List.map_cons,scaledDerivatives,Function.comp_apply]
    rw [ih]
    let g:=scaledDerivatives ρ (l.map twoCoordinates) f
    have hg:DifferentiableAt ℝ g (pull x z):=
      ((ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ hf).differentiable (by simp)) _
    exact congrArg (fun v:ℝ=>ρ*v) (composed_partial x z g hg i)

omit [DecidableEq ι] in
/-- A physical affine section with the center held fixed preserves
uniform polynomial domination. This qualitative integrability step
does not enter any complete operator price or dimension constant. -/
theorem uniform_pull {Ω:Type*} (x:E) (F:Ω→X→ℝ) (h:UniformGrowth F):
    UniformGrowth (fun t z=>F t (pull x z)):=by
  obtain ⟨C,hC,k,h⟩:=h
  let J:ℝ:=1+‖includeBlock (none:Option Bool) x‖+‖(twoBlocks:W→L[ℝ]X)‖
  have hJ:0<J:=by dsimp [J];positivity
  have hbase(z:W):‖pull x z‖≤J*(1+‖z‖):=by
    have hh:‖pull x z‖≤‖includeBlock (none:Option Bool) x‖+‖(twoBlocks:W→L[ℝ]X)‖*‖z‖:=
      (norm_add_le _ _).trans (add_le_add le_rfl (twoBlocks.le_opNorm z))
    refine hh.trans ?_
    dsimp [J]
    have hx₀:=norm_nonneg (includeBlock (none:Option Bool) x)
    nlinarith only [hx₀,norm_nonneg z,norm_nonneg (twoBlocks:W→L[ℝ]X),
      mul_nonneg hx₀ (norm_nonneg z)]
  let B:=1+2*J^2
  refine ⟨C*B^k,by dsimp [B];positivity,k,fun t z=>(h t (pull x z)).trans ?_⟩
  have h₀:‖pull x z‖^2≤J^2*(1+‖z‖)^2:=by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbase z) _
  have h₁:(1+‖z‖)^2≤2*(1+‖z‖^2):=by nlinarith only [sq_nonneg (‖z‖-1)]
  have h₂:=mul_le_mul_of_nonneg_left h₁ (sq_nonneg J)
  have hB:1+‖pull x z‖^2≤B*(1+‖z‖^2):=by dsimp [B];nlinarith only [h₀,h₂,sq_nonneg ‖z‖]
  calc
    _≤C*(B*(1+‖z‖^2))^k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB _) hC
    _=_:=by rw [mul_pow];ring

theorem fixed_center_good (x:E) (f:X→ℝ) (hF:Good f):Good (f ∘ pull x):=by
  have hB:ContDiff ℝ ∞ (twoBlocks:W→L[ℝ]X):=ContinuousLinearMap.contDiff _
  have hL:ContDiff ℝ ∞ (pull x):=contDiff_const.add hB
  refine ⟨hF.smooth.comp hL,fun ds=>?_⟩
  rw [derivative_pull 1 x f hF.smooth ds]
  have H:UniformGrowth (fun _ : Unit=>scaledDerivatives 1 (ds.map twoCoordinates) f):=
    UniformGrowth.fixed (hF.grow _)
  obtain ⟨C,hC,k,h⟩:=uniform_pull x _ H
  exact ⟨C,hC,k,h ()⟩
end
end ColdStartV13.SignedAngularFrozenGrowth
#print axioms ColdStartV13.SignedAngularFrozenGrowth.derivative_pull
#print axioms ColdStartV13.SignedAngularFrozenGrowth.fixed_center_good
end


section
-- module fragment GradePrefixQual
open Set Filter Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockProductRows ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.SignedAngularFiberJets ColdStartV13.SignedAngularCompletePrefix
open ColdStartV13.SignedAngularIntegralFamily ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.SignedAngularFrozenGrowth ColdStartV13.SignedAngularLeafGrade
open ColdStartV13.SignedAngularGradePrefix ColdStartV13.SignedAngularJoinLayout
open ColdStartV13.VisitGaussianAdmissible
open private ColdStartV13.VisitGaussianPhysicalOutput.homogeneous from ColdStartV13.VisitGaussianPhysicalOutput
open private ColdStartV13.VisitGaussianOperatorAlgebra.scaled from ColdStartV13.VisitGaussianOperatorAlgebra
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.VisitGaussianSplitRule.append_sd from ColdStartV13.VisitGaussianSplitRule
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitGaussianFixedCenter
namespace ColdStartV13.SignedAngularGradePrefixQual
noncomputable section

section Affine
universe u
variable {Y Z W:Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem pre_affine (n:ℕ) (F:ℝ→Y→Z) (h:FiberCN n F) (b:Y) (L:W→L[ℝ]Y):
    FiberCN n (fun t z=>F t (b+L z)):=by
  induction n generalizing Z with
  | zero=>
    exact (fiber_zero_iff _).mpr (((fiber_zero_iff _).mp h).comp
      (continuous_fst.prodMk ((L.continuous.comp continuous_snd).const_add b)))
  | succ n ih=>
    obtain ⟨h₀,h₁,h₂⟩:=(fiber_succ_iff n _).mp h
    have hb: ∀t, Differentiable ℝ (fun z:W=>F t (b+L z)):=
      fun t=>(h₁ t).comp (L.differentiable.const_add b)
    refine (fiber_succ_iff n _).mpr ⟨h₀.comp (continuous_fst.prodMk
      ((L.continuous.comp continuous_snd).const_add b)),hb,?_⟩
    let P:(Y→L[ℝ]Z)→L[ℝ](W→L[ℝ] Z):=(ContinuousLinearMap.compL ℝ W Y Z).flip L
    have he:(fun t z=>fderiv ℝ (fun w:W=>F t (b+L w)) z)=
        (fun t z=>P (fderiv ℝ (F t) (b+L z))) :=by
      funext t z
      exact ((((h₁ t) (b+L z)).hasFDerivAt).comp z (L.hasFDerivAt.const_add b)).fderiv
    rw [he]
    exact FiberCN.post _ (ih _ h₂) P
end Affine

variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "W"=>V (Bool×ι)
local notation "X"=>V K

theorem matrix_prefix_graded {ρ Λ C:ℝ} (hΛ:0≤Λ) {L m:ℕ} {x:E} {l b:ℝ} (hlb:l≤b) (hbl:b-l≤1)
    (A:ℝ→Mat K) (H:∀t,Grade ρ Λ L m C (A t) x)
    (hF:∀i j n,FiberCN n (fun t=>A t i j))
    (hG:∀r ds i j,UniformGrowth (fun t=>scaledDerivatives r ds (A t i j))):
    Grade ρ Λ L m C (integrateMatrix l b A) x:=by
  apply grade_prefix hΛ hlb hbl A H hF
  · intro j I O _ _ e v w k
    let u:=Sum.elim w v ∘ e
    let ds:=List.ofFn (fun l=>u (.inl (.inl l)))
    let r:=u (.inl (.inr PUnit.unit))
    let c:=u (.inr PUnit.unit)
    change FiberCN k (fun t z=>scaledDerivatives ρ ds (A t r c) (pull x z))
    exact pre_affine k _ (derivative_family _ (hF r c) ρ ds k) (includeBlock none x) twoBlocks
  · intro j I O _ _ e v w r ds
    let u:=Sum.elim w v ∘ e
    let js:=List.ofFn (fun l=>u (.inl (.inl l)))
    let i:=u (.inl (.inr PUnit.unit))
    let o:=u (.inr PUnit.unit)
    have hE:(fun t=>scaledDerivatives r ds (layout e (locatedJet (A t) ρ x j) v w))=
        (fun t z=>scaledDerivatives r (List.map twoCoordinates ds)
          (scaledDerivatives ρ js (A t i o)) (pull x z)):=by
      funext t
      change scaledDerivatives r ds (scaledDerivatives ρ js (A t i o) ∘ pull x)=_
      exact derivative_pull r x _ (ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ js
        (contDiff_infty.mpr fun k=>fiber_at_time k _ (hF i o k) t)) ds
    rw [hE]
    have hAg(t:ℝ):Good (A t i o):=by
      refine ⟨contDiff_infty.mpr (fun k=>fiber_at_time k _ (hF i o k) t),fun ds=>?_⟩
      obtain ⟨c,hc,k,H⟩:=hG 1 ds i o
      exact ⟨c,hc,k,H t⟩
    let dl:=List.map twoCoordinates ds
    let c:=ρ^js.length*r^dl.length
    have he(t:ℝ)(z:W):
        scaledDerivatives r dl (scaledDerivatives ρ js (A t i o)) (pull x z)=
          c*scaledDerivatives 1 (dl++js) (A t i o) (pull x z):=by
      rw [ColdStartV13.VisitGaussianPhysicalOutput.homogeneous ρ js (A t i o) (hAg t).smooth]
      rw [ColdStartV13.VisitGaussianOperatorAlgebra.scaled r (ρ^js.length) dl _ ((hAg t).scaleDer 1 js)]
      rw [ColdStartV13.VisitGaussianPhysicalOutput.homogeneous r dl _ ((hAg t).scaleDer 1 js).smooth,
        ColdStartV13.VisitGaussianSplitRule.append_sd]
      dsimp only [c]
      ring
    change UniformGrowth (fun t z=>scaledDerivatives r dl (scaledDerivatives ρ js (A t i o)) (pull x z))
    simp_rw [he]
    exact (UniformGrowth.fixed (growth_const _)).mul (uniform_pull x _ (hG 1 _ i o))

end
end ColdStartV13.SignedAngularGradePrefixQual
#print axioms ColdStartV13.SignedAngularGradePrefixQual.matrix_prefix_graded
end

