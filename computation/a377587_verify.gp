\\ Verify the square divisors without relying on the search implementation.
check(n)={
  if(n%2!=1 || n<=2^13,error("expected an odd integer exceeding 2^13"));
  for(k=1,13,
    my(v=n-2^k,f=factor(v),p=0);
    for(j=1,matsize(f)[1],if(f[j,2]>=2,p=f[j,1];break));
    if(!p || !isprime(p) || v%(p*p),error("missing prime-square witness"));
    print(k," ",p," ",v/(p*p))
  );
  my(k=14);
  while(n>2^k && !issquarefree(n-2^k),k++);
  if(n>2^k,print("first successful exponent ",k," factorization ",factor(n-2^k)))
}
check(eval(getenv("A377587_CANDIDATE")));
