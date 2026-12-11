import BurnsideOdd.FinWideB
import BurnsideOdd.TwoWideF

namespace BurnsideOdd.LayoutStageNs
open RankCtx

variable {α : Type*} {C : RankCtx α}

theorem root_prefix_of_compl {a x y v : List α} (hn : 1 ≤ C.n)
    (comp : C.IsCompl a (x ++ y) v) (hx : a.length ≤ x.length) : a <+: x := by
  obtain ⟨r,hr,_⟩ := comp
  have h : x <+: (List.replicate C.n a).flatten := ⟨y ++ r,by simpa [List.append_assoc] using hr⟩
  have p : a <+: (List.replicate C.n a).flatten := by
    obtain ⟨k,hk⟩ : ∃ k, C.n = k+1 := ⟨C.n-1, by omega⟩
    rw [hk,List.replicate_succ,List.flatten_cons]
    exact List.prefix_append _ _
  exact List.prefix_of_prefix_length_le p h hx

theorem turn_in_factor (ax : C.Axioms) {P x y S A Q a v : List α}
    (hn : 1 ≤ C.n)
    (original : C.MaxOcc P (x ++ y) S) (root : a ∈ C.Root)
    (comp : C.IsCompl a (x ++ y) v)
    (seed : (C.τ+1)*a.length ≤ x.length) (factor : A = P ++ x ++ Q)
    (old : A ∈ C.Can)
    (cap : ∀ z, z <:+: A → FracPower a z → z.length + 2*(C.τ*a.length) ≤ C.n*a.length) :
    ∃ t S' v' W L D₁ D₂ D₃ M E₁ E₂ E₃ R,
      A = P ++ (x ++ t) ++ S' ∧ C.IsCompl a (x ++ t) v' ∧
      S47h.TurnG C A W P (x ++ t) S' a v' ∧
      C.Type2 P S' v' L D₁ D₂ D₃ M E₁ E₂ E₃ R ∧
      v' ++ winv C.inv (x ++ t) = (List.replicate C.n (winv C.inv a)).flatten := by
  have fx : FracPower a x := S47.frac_sub comp.fracPower (List.prefix_append x y).isInfix
  obtain ⟨P₀,l,t,S',hP,hQ,maximal⟩ := C.exists_maxOcc ⟨a,root,fx⟩ P Q
  obtain ⟨b,hb,fb⟩ := maximal.1
  have fbx := S47.frac_sub fb (⟨l,t,rfl⟩ : x <:+: l ++ x ++ t)
  have eqLen := ax.root_length_eq root hb fx fbx seed
  have one : a.length ≤ x.length := by rw [Nat.add_mul,Nat.one_mul] at seed; omega
  have left : l = [] := by
    have glued := S47.frac_glue (x₁ := l) (x₂ := x) (ax.root_primitive b hb).length_pos eqLen
      (S47.frac_sub fb (List.prefix_append (l ++ x) t).isInfix) comp.fracPower
      (eqLen.trans_le one)
    exact (original.2 l [] P₀ S hP (by simp)
      ⟨b,hb,by simpa [List.append_assoc] using glued⟩).1
  subst l
  simp only [List.nil_append] at maximal fb
  simp only [List.append_nil] at hP
  subst P₀
  have eqA : A = P ++ (x ++ t) ++ S' := by rw [factor,hQ]; simp only [List.append_assoc]
  have fa : FracPower a (x ++ t) := by
    have glued := S47.frac_glue (x₁ := []) (x₂ := x) (ax.root_primitive a root).length_pos
      eqLen.symm (by simpa using fx) fb one
    simpa using glued
  have bound := cap (x ++ t) ⟨P,S',eqA.symm⟩ fa
  obtain ⟨a',ha',eLen,v',neg⟩ := ax.exists_compl root fa (by omega)
  have same : a' = a := List.IsPrefix.eq_of_length
    (List.prefix_of_prefix_length_le (root_prefix_of_compl hn neg (eLen.trans_le one))
      (root_prefix_of_compl hn comp one) eLen.le) eLen
  subst a'
  have minLen : C.τ*a.length ≤ (x ++ t).length := by
    rw [List.length_append]; rw [Nat.add_mul,Nat.one_mul] at seed; omega
  obtain ⟨L,D₁,D₂,D₃,M,E₁,E₂,E₃,R,turn⟩ := ax.lemma_4_25 a root P (x++t) S' v'
    (eqA ▸ old) maximal neg minLen bound
  exact ⟨t,S',v',C.can (P ++ v' ++ S'),L,D₁,D₂,D₃,M,E₁,E₂,E₃,R,eqA,neg,
    ⟨eqA,old,maximal,root,Or.inl neg,rfl⟩,turn,neg.append_winv⟩

end BurnsideOdd.LayoutStageNs
