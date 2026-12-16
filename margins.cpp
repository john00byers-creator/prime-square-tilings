// Projected coverage test for a P by P board. See the accompanying research note.
// Build with g++ -std=c++17 -O3 -DSIDE=13 margins.cpp -o margins
// Run in a writable temporary directory. Temporary streams close on exit.
#include <algorithm>
#include <cassert>
#include <unistd.h>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
#ifndef SIDE
#define SIDE 13
#endif
constexpr int P=SIDE, H=P/2, N=64;
static_assert(P>=3 && P%2==1 && P<=13);
using U=__uint128_t;
using L=uint64_t;
constexpr U ones=((U(1)<<(P*5))-1)/31, high=ones*16, full=ones*P, bias=ones*(15-P);
U rev(U a,int w){U b=0; while(w--){b=b*32+(a&31);a>>=5;}return b;}
struct Record{L key;uint32_t id;};
static FILE* streams[H+1][N];
vector<U> prof;
uint64_t ways[P],stored[P],edges[H+1];
map<L,int> matches[H+1];
int bucket(L key){
 key^=key>>30;key*=0xbf58476d1ce4e5b9ULL;
 key^=key>>27;key*=0x94d049bb133111ebULL;
 return (key^(key>>31))%N;
}
void record(int t,U s,uint32_t id){
 ways[t]++;
 // Reflecting all summands reverses their sum. Keep one representative.
 if(s>rev(s,P))return;
 stored[t]++;
 // For a short side of the join, store the sum. For the longer, store
 // its reversed complement. Its total restores the omitted last digit.
 if(t>H){s=full-rev(s,P);t=P-t;id|=1u<<31;}
 L key=L(s&((U(1)<<(5*(P-1)))-1));
 FILE* f=streams[t][bucket(key)];
 if(fwrite(&key,8,1,f)!=1 || fwrite(&id,4,1,f)!=1)abort();
}
void visit(const U* option, int t,U s,uint32_t id){
 if(t)record(t,s,id);
 if(t==P-1)return;
 for(;*option;++option){
  U v=s+*option;
  if(!((v+bias)&high))visit(option,t+1,v,id);
 }
}
void profiles(U a,int w,int left){
 if(!left){
  U b=rev(a,w);
  if(w<2 || a>b)return;
  uint32_t id=prof.size();prof.push_back(a);
  U opt[2*P+1];int m=0;
  for(int j=0;j<=P-w;j++){
   opt[m++]=a<<(5*j);
   if(a!=b)opt[m++]=b<<(5*j);
  }
  opt[m]=0;visit(opt,0,0,id);return;
 }
 if(w==P)return;
 for(int j=(w==0);j<=left;j++)profiles(a*32+j,w+1,left-j);
}
void combine(int t,FILE* f){
 if(fseek(f,0,SEEK_END))abort();
 long bytes=ftell(f); if(bytes<0||bytes%12)abort();
 rewind(f);
 vector<Record> a(bytes/12);
 for(auto& e:a)
  if(fread(&e.key,8,1,f)!=1 || fread(&e.id,4,1,f)!=1)abort();
 if(fclose(f))abort();
 sort(a.begin(),a.end(),[](Record a,Record b){
   return a.key==b.key?a.id<b.id:a.key<b.key;});
 a.erase(unique(a.begin(),a.end(),[](Record a, Record b){
   return a.key==b.key && a.id==b.id;}),a.end());
 for(size_t i=0;i<a.size();){
  size_t j=i,k;
  while(j<a.size()&&a[j].key==a[i].key&&a[j].id<(1u<<31))++j;
  for(k=j;k<a.size()&&a[k].key==a[i].key;++k){
   uint32_t y=a[k].id^(1u<<31);
   for(size_t r=i;r<j;r++){
    uint32_t x=a[r].id;
    matches[t][(L(x)<<32)|y]=1;
   }
  }
  i=k;
 }
}
void print(U a){
 cout<<"[";
 for(int i=0;a;i++,a>>=5)cout<<(i?",":"")<<int(a&31);
 cout<<"]";
}
int main(){
 for(int t=1;t<=H;t++)for(auto& f:streams[t]){
  char path[]="margin-XXXXXX";int fd=mkstemp(path);if(fd<0)abort();if(unlink(path))abort();f=fdopen(fd,"w+b");if(!f)abort();setvbuf(f,nullptr,_IOFBF,65536);
 }
 profiles(0,0,P);
 cout<<"Side "<<P<<", profiles "<<prof.size()<<endl;
 for(int t=1;t<P;t++)cout<<"copies "<<t<<" multisets "<<ways[t]<<" stored "<<stored[t]<<endl;
 for(int t=1;t<=H;t++){
  for(auto f:streams[t])combine(t,f);
  int pairs=0;
  for(auto [key,unused]:matches[t]){
   uint32_t i=key>>32,j=key;
   if(i>j || !matches[t].count((L(j)<<32)|i))continue;
   ++pairs;cout<<t<<" ";print(prof[i]);cout<<" ";print(prof[j]);cout<<'\n';
  }
  cout<<"t "<<t<<" directed "<<matches[t].size()<<" reciprocal "<<pairs<<endl;
 }
}
