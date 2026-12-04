import BurnsideOdd.Sp12YSigned

namespace BurnsideOdd.Sp12Y

open RankCtx RankR L510

variable {α : Type*} {Y : SideSys ℕ α} {lam idx : ℕ → ℕ}

def OwnVerdict (Y : SideSys ℕ α) (lam : ℕ → ℕ) (a : ℕ) (v : Bool → Bool) : Prop :=
  ∀ σ, Y.Cfg σ → ∀ z d, Y.Side σ a z d → ∀ label,
    Cmp (v (decide (a∈σ))) (2*z.length) (lam label*d)

theorem fixed_site_stops {a p : ℕ} {v : Bool → Bool} (ax : Y.Ax) (fixed : OwnVerdict Y lam a v)
    {kind : Bool} {seq σ : List ℕ} (cand : Y.Cand lam idx kind seq σ)
    (member : seq[p]?=some a) (later : 1≤p) : seq.length=p+1 := by
  have plen := lt_of_getElem? member
  by_contra! ne
  have room : p+1<seq.length := by omega
  let b := seq[p+1]
  have nb : seq[p+1]?=some b := List.getElem?_eq_getElem room
  have cfg : Y.Cfg σ := ⟨cand.common.nodup,fun j hj => cand.common.consecutive.subset (cand.common.sub j hj)⟩
  have bl := cand.common.consecutive.subset (List.mem_of_getElem? nb)
  have succ := succOf_of_infix cand.common.consecutive ax.nodup member nb
  have diff := succOf_ne _ ax.nodup succ
  obtain ⟨z,B,side,low⟩ := cand.c2 p a later room member
  obtain ⟨w,D,other,high⟩ := cand.common.c4 (p+1) b a (by omega) nb (by simpa using member)
  have h₁ := fixed σ cfg z B side (idx p)
  have h₂ := fixed _ (cfg.tog bl) w D other (idx p)
  have bit : decide (a∈toggle b σ)=decide (a∈σ) := by simp only [mem_toggle_of_ne diff]
  rw [bit] at h₂
  rw [show p+1-1=p by omega] at high
  cases e : v (decide (a∈σ)) <;> simp only [e,Cmp] at h₁ h₂ <;> omega

theorem finish_fixed_site {a : ℕ} {v : Bool → Bool} (ax : Y.Ax)
    (ord : Y.labels.Pairwise (· < ·)) (fixed : OwnVerdict Y lam a v)
    {seq σ : List ℕ} (cm : Y.CertCommon lam idx seq σ) (last : seq.getLast?=some a)
    (internal : ∀ p b, 1≤p → p+1<seq.length → seq[p]?=some b →
      ∃ z B, Y.Side σ b z B ∧ 2*z.length≤lam (idx p)*B) :
    Y.Cand lam idx (v (decide (a∈σ))) seq σ := by
  have cfg : Y.Cfg σ := ⟨cm.nodup,fun b hb => cm.consecutive.subset (cm.sub _ hb)⟩
  have ha := cm.consecutive.subset (List.mem_of_getLast? last)
  refine ⟨cm,internal,?_,?_⟩
  · intro b h
    have e : b=a := Option.some.inj (h.symm.trans last)
    subst b
    obtain ⟨z,B,s⟩ := ax.exists_side ha cm.nodup
    exact ⟨z,B,s,fixed _ cfg _ _ s _⟩
  · intro b c h right
    have e : b=a := Option.some.inj (h.symm.trans last)
    subst b
    obtain ⟨lt,mem⟩ := rightOf_lt ord right
    have out := SideSys.NdAgree.not_mem_of_rightOf ax.nodup cm.consecutive last right
    have cfg' : Y.Cfg (c::σ) := ⟨List.nodup_cons.mpr ⟨fun hit => out (cm.sub c hit),cm.nodup⟩,
      by simpa using And.intro mem cfg.2⟩
    obtain ⟨z,B,s⟩ := ax.exists_side ha cfg'.1
    exact ⟨z,B,s,by simpa only [List.mem_cons,Nat.ne_of_lt lt,false_or] using fixed _ cfg' _ _ s (idx (seq.length-1))⟩

end BurnsideOdd.Sp12Y
