"""Certified lower bound from the rank integral. Integer and rational arithmetic only."""
from fractions import Fraction as Q
from math import comb
from verify import exp_bound, numbers

S = 10**120

def updiv(a,b):
    return (a+b-1)//b

def pow_up(a,n):
    # Inputs and outputs scaled by S. All products are rounded up.
    out=S
    while n:
        if n%2:
            out=updiv(out*a,S)
        n//=2
        a=updiv(a*a,S)
    return out

def binomial_small(n, v, count=31):
    # Upper bounds on P(Bin(n,v)=j) for j=0,...,count-1.
    a=S*v.numerator//v.denominator
    assert a*v.denominator==S*v.numerator
    return [updiv(comb(n,j)*pow_up(a,j)*pow_up(S-a,n-j),S)
            for j in range(count)]

def U(t,upper):
    # A narrow interval for exp(-t)*(1+t), with endpoints on the S grid.
    if t==0:return Q(1)
    f=exp_bound(t,upper)*(1+t)
    return Q(-((-S*f)//1) if upper else S*f//1,S)

def lower():
    # t is measured in units 1/p. Rates differ by a factor 5.
    # A tagged cold page is protected if at least 31 others are older.
    # Sum a right-endpoint lower bound, omitting the positive tail.
    prev=Q(1)
    total=Q(0)
    for j in range(1,2401):
        t=Q(j,200)
        hot=binomial_small(4096,U(t,False))
        cold=binomial_small(31,U(t/5,False))
        bad=sum(hot[i]*sum(cold[:31-i]) for i in range(31))
        success=max(0,S*S-bad)
        mass=prev-U(t/5,True)
        assert mass>0
        total+=mass*Q(success,S*S)
        prev=U(t/5,False)
    protected=32*total
    assert protected>Q(14928,1000)
    rate=(30+4*(protected-2))/20512
    assert rate>Q(39836,10**7)
    upper=numbers()
    L,ceiling=Q(39836,10**7),Q(15114,10**7)
    assert rate>L and upper<ceiling
    assert L>Q(2635,1000)*ceiling
    p,q=Q(5,20512),Q(1,20512)
    assert (p-q)*32*2/q==256
    N=100_000_000
    assert L*N-256>Q(204,100)*(ceiling*N+43620)
    print('Protected cold pages, lower bound:',float(protected))
    print('LRU-2, miss rate lower bound:',float(rate))
    print('Certified ratio > 2.635 against the timeout policy')
    print('Cold-start expected count ratio > 2.04 for N >= 100,000,000')
    return rate

if __name__=='__main__':
    lower()

