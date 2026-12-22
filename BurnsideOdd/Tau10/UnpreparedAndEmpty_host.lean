import BurnsideOdd.Tau10.UnpreparedAndEmpty_return

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx S71 S47h

variable {α : Type*} {C : RankCtx α}

theorem receiver_eighty (ax : C.Axioms) (tau : C.τ = 10) {c P d U : List α}
    {m : ℕ} (hc : c ∈ C.Root) (hm : 31 ≤ m)
    (W : P ++ (GapMid.pw c m ++ d) ++ U ∈ C.Can) :
    P ++ (GapMid.pw c 80 ++ d) ++ U ∈ C.Can := by
  have split (i j : ℕ) (eq : m = i+j) :
      P ++ GapMid.pw c i ++ (GapMid.pw c j ++ (d ++ U)) ∈ C.Can := by
    simpa only [eq,GapMid.pw_add,List.append_assoc] using W
  have left := split 10 (m-10) (by omega)
  have right := split (m-10) 10 (by omega)
  have right' : (P ++ GapMid.pw c (m-10)) ++ GapMid.pw c 10 ++ (d ++ U) ∈ C.Can := by
    simpa only [List.append_assoc] using right
  have host := ax.ih_11 c hc P (GapMid.pw c (m-10) ++ (d ++ U))
    (P ++ GapMid.pw c (m-10)) (d ++ U) 80 (by omega) (tau ▸ left) (tau ▸ right')
  simpa only [List.append_assoc] using host

private theorem same_period {c b z : List α} (hb : b ∈ C.Root) (ax : C.Axioms)
    (read : FracPower b z) (sub : c <:+: z) (len : b.length = c.length) :
    FracPower c z := by
  obtain ⟨j,hj⟩ := Sec72.eq_rotate_pow_of_frac (k:=1) (S71.fracPower_infix read sub)
    (by simpa using len.symm)
  simp only [List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil] at hj
  exact hj ▸ S71b.fracPower_rotate (ax.root_primitive _ hb).length_pos read j

theorem receiver_maximal (ax : C.Axioms) (tau : C.τ = 10) {c P d U : List α}
    {m : ℕ} (hc : c ∈ C.Root) (pre : d <+: c) (proper : d.length < c.length)
    (orig : C.MaxOcc P (GapMid.pw c m ++ d) U) :
    C.MaxOcc P (GapMid.pw c 80 ++ d) U := by
  let q := GapMid.pw c 80 ++ d
  have fq : FracPower c q := fracPower_block 80 pre
  have big : (C.τ+1)*c.length ≤ q.length := by
    simp only [q,List.length_append,GapMid.length_pw,tau]; omega
  have contains : c <:+: q := by
    have h := pow_infix_block (a:=c) d (show 1 ≤ 80 by decide)
    simpa only [List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil] using h
  have ext {z : List α} (sub : q <:+: z) (f : C.IsFrac z) : FracPower c z := by
    obtain ⟨b,hb,fb⟩ := f
    exact same_period hb ax fb (contains.trans sub)
      (ax.root_length_eq hc hb fq (fracPower_infix fb sub) big)
  rw [maxOcc_iff_neighbours] at orig ⊢
  refine ⟨⟨c,hc,fq⟩,?_,?_⟩
  · intro x hx h
    have f := ext (List.suffix_cons x q).isInfix h
    exact orig.2.1 x hx ⟨c,hc,fracPower_cons_block m pre
      (getLast?_of_fracPower_cons (ax.root_primitive _ hc) (by decide : 1 ≤ 80) pre f)⟩
  · intro x hx h
    have f := ext (List.prefix_append q [x]).isInfix h
    exact orig.2.2 x hx ⟨c,hc,fracPower_block_concat m pre
      (getElem?_of_fracPower_concat (ax.root_primitive _ hc) (by decide : 1 ≤ 80) pre proper f)⟩

theorem receiver_turn (ax : C.Axioms) (tau : C.τ = 10) (floor : 377 ≤ C.n)
    {c P d U : List α} {m : ℕ} (hc : c ∈ C.Root) (hm : 31 ≤ m)
    (pre : d <+: c) (proper : d.length < c.length)
    (W : P ++ (GapMid.pw c m ++ d) ++ U ∈ C.Can)
    (maxW : C.MaxOcc P (GapMid.pw c m ++ d) U) :
    ∃ v, TurnG C (P ++ (GapMid.pw c 80 ++ d) ++ U) (C.can (P ++ v ++ U))
      P (GapMid.pw c 80 ++ d) U c v ∧ (C.n-81)*c.length < v.length := by
  obtain ⟨t,ht⟩ := pre
  let tail := t ++ GapMid.pw c (C.n-81)
  have decomp : (GapMid.pw c 80 ++ d) ++ tail = GapMid.pw c C.n := by
    have split : C.n = (80+1)+(C.n-81) := by omega
    conv_rhs => rw [split,GapMid.pw_add,GapMid.pw_add]
    simp only [tail,GapMid.pw,List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.append_assoc,←ht]
  have comp : C.IsCompl c (GapMid.pw c 80 ++ d) (winv C.inv tail) := ⟨tail,decomp,rfl⟩
  refine ⟨_,⟨rfl,receiver_eighty ax tau hc hm W,receiver_maximal ax tau hc ⟨t,ht⟩ proper maxW,
    hc,Or.inl comp,rfl⟩,?_⟩
  have := congrArg List.length ht
  simp only [List.length_append] at this
  rw [winv_length]
  simp only [tail,List.length_append,GapMid.length_pw]; omega

theorem receiver_inverse (ax : C.Axioms) (tau : C.τ = 10) (side : C.S = 10)
    (floor : 377 ≤ C.n) {H H' P c d U v : List α} (proper : d.length < c.length)
    (turn : TurnG C H H' P (GapMid.pw c 80 ++ d) U c v) :
    ∃ L D₁ D₂ D₃ rem E₁ E₂ E₃ R pre x y post b back,
      C.Type2 P U v L D₁ D₂ D₃ rem E₁ E₂ E₃ R ∧
      L ++ D₃ = pre ++ x ∧ E₃ ++ R = y ++ post ∧
      H' = pre ++ (x ++ rem ++ y) ++ post ∧
      TurnG C H' H pre (x ++ rem ++ y) post b back ∧ b.length = c.length ∧
      (C.n-101)*c.length < (x ++ rem ++ y).length ∧
      (x ++ rem ++ y).length < (C.n-60)*c.length := by
  have fl := Nat.mul_le_mul_right c.length floor
  obtain ⟨_,L,d₁,d₂,d₃,rem,e₁,e₂,e₃,R,T,_,p,x,y,q,b,back,pl,qr,word,_,ret,eq,lo,hi⟩ :=
    S47i.cor_4_36 ax (by omega) turn
      (by rw [tau,List.length_append,GapMid.length_pw]; omega)
      (by rw [tau,List.length_append,GapMid.length_pw]; omega)
  refine ⟨L,d₁,d₂,d₃,rem,e₁,e₂,e₃,R,p,x,y,q,b,back,T,pl,qr,word,ret,eq,?_,?_⟩
  all_goals simp only [List.length_append,GapMid.length_pw,side] at lo hi ⊢
  all_goals rw [Nat.sub_mul]; omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
